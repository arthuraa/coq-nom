From HB Require Import structures.

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.

From extructures Require Import ord fset ffun fperm.

From nominal Require Import axioms name structures bound.
From nominal.instances Require Import trivial name function prod fset.
From nominal.support Require Import basic function infer fresh.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Name abstraction

    The traditional theory of name abstraction (Gabbay and Pitts; Pitts,
    "Nominal Sets", chapter 4), for any [nominalType], decidable or not.
    Freshness ([fresh_for]) is defined in [nominal.support.fresh].

    - [abstr X] is the set of abstractions [Abs a x] of a name [a] in a value
      [x], defined as [bound] over [name * X] with [a] as the bound name.
      Two abstractions are equal when the names and bodies coincide, or when
      the second name is fresh for the first body and swapping the names
      maps one body to the other ([Abs_eqP]).  Equivalently, swapping with
      any name fresh for both bodies gives the same value ([Abs_eq_any],
      [Abs_eq_some]).  [Abs a] is injective ([Abs_inj]); [Abs a x] is
      supported by any support of [x] without [a] ([supp_Abs]), and the
      names fresh for it are [a] and those fresh for [x] ([fresh_for_Abs]).
      Every abstraction has the form [Abs a x] for [a] outside a given
      finite set ([Abs_fresh_ind]).
    - Concretion: [conc h] instantiates the abstraction [ax] with a name [b]
      fresh for it, given [h : fresh_for b ax] ([concK], [concE]).
    - Recursion: a finitely supported [f : name -> X -> Y] that satisfies
      the freshness condition for binders ([fresh_for a f ->
      fresh_for a (f a x)]) induces [abstr_rec] with [abstr_rec (Abs a x) =
      f a x] for [a] fresh for [f] ([abstr_recE]).  [abstr_map] is the
      functorial action of [abstr] on finitely supported functions
      ([abstr_mapE]).

    When [X] is a [decNominalOrdType], so is [abstr X], and [names (Abs a x)
    = names x `\` fset1 a] ([names_Abs]). *)

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

(** ** Abstractions *)

Definition abstr_l (X : nominalType) (p : name * X) : {fset name} :=
  fset1 p.1.

#[global] Instance abstr_l_eqvar (X : nominalType) :
  Equivariant (@abstr_l X).
Proof.
by apply/eqvarIf => s [a x]; rewrite /abstr_l renamefsE imfset_fset1.
Qed.

Abbreviation abstr X := (bound (@abstr_l X)).

HB.lock Definition Abs (X : nominalType) (a : name) (x : X) : abstr X :=
  bind (a, x).

Section Abstraction.

Variable X : nominalType.

Implicit Types (a b c : name) (x y : X) (ax : abstr X).
Implicit Types (s : {fperm name}) (N : {fset name}).

Lemma rename_Abs s a x : rename s (Abs a x) = Abs (s a) (rename s x).
Proof. by rewrite Abs.unlock rename_bind renamepE. Qed.

#[global] Instance Abs_eqvar : Equivariant (@Abs X).
Proof. by apply/eqvarIf2 => s a x; rewrite rename_Abs. Qed.

Lemma Abs_ind (P : abstr X -> Prop) :
  (forall a x, P (Abs a x)) -> forall ax, P ax.
Proof.
move=> PA ax; elim/bound_ind: ax => -[a x].
by move: (PA a x); rewrite Abs.unlock.
Qed.

#[local] Lemma supp_pair a x N : supp x N -> supp (a, x) (a |` N).
Proof.
move=> fsx s dis; rewrite renamepE /= renamenE.
rewrite (finsupp_fix dis) ?in_fset1U ?eqxx // fsx //.
by apply: fdisjointSr dis; exact: fsubsetUr.
Qed.

Lemma supp_Abs a x N : supp x N -> supp (Abs a x) (N `\` fset1 a).
Proof.
move=> /(supp_pair (a := a)) /(supp_bind (l := @abstr_l X)).
rewrite Abs.unlock; apply: suppS; apply/fsubsetP => n.
by rewrite /abstr_l /= !in_fsetD in_fset1U in_fset1; case: eqP.
Qed.

Lemma Abs_inj a : injective (@Abs X a).
Proof.
move=> x y; rewrite Abs.unlock => /bindE [s [N [fsN dis]]].
rewrite renamepE /= renamenE => -[sa <-].
have dis' : finsupp s `#` N.
  apply/fdisjointP => n ns; apply/negP => nN.
  have na : n != a.
    by apply/eqP => ena; rewrite ena mem_finsupp sa eqxx in ns.
  move/fdisjointP/(_ n ns): dis.
  by rewrite /abstr_l /= in_fsetD in_fset1 na nN.
by move: (fsN s dis'); rewrite renamepE => -[_ ->].
Qed.

Lemma Abs_supp a x N : supp (Abs a x) N -> supp x (a |` N).
Proof.
move=> fsA s dis; apply: (@Abs_inj a).
have dis' : finsupp s `#` N by apply: fdisjointSr dis; exact: fsubsetUr.
by rewrite -[in RHS](fsA s dis') rename_Abs (finsupp_fix dis) ?in_fset1U ?eqxx.
Qed.

Lemma fresh_for_Abs_same a x : fresh_for a (Abs a x).
Proof.
have [N fsN] := nominalP x; exists (N `\` fset1 a); first exact: supp_Abs.
by rewrite in_fsetD in_fset1 eqxx.
Qed.

Lemma fresh_for_Abs b a x : fresh_for b (Abs a x) <-> b = a \/ fresh_for b x.
Proof.
rewrite Abs.unlock; split.
- case/fresh_for_bind => [|/fresh_for_pair [_ bx]]; last by right.
  by rewrite /abstr_l /= in_fset1 => /eqP ->; left.
- move=> h; apply/fresh_for_bind; rewrite /abstr_l /= in_fset1.
  have [->|ba] := eqVneq b a; [by left|right].
  case: h => [eba|bx]; first by rewrite eba eqxx in ba.
  by apply/fresh_for_pair; split=> //; apply/fresh_for_name.
Qed.

(** Alpha-equivalence: renaming the bound name to a fresh one. *)

Lemma Abs_alpha a b x :
  fresh_for b x -> Abs a x = Abs b (rename (fperm2 a b) x).
Proof.
move=> bx; have := rename_Abs (fperm2 a b) a x; rewrite fperm2L => <-.
rewrite fresh_for_swap //; first exact: fresh_for_Abs_same.
by apply/fresh_for_Abs; right.
Qed.

Lemma Abs_eqP a x b y :
  Abs a x = Abs b y <->
  (a = b /\ x = y) \/ (fresh_for b x /\ rename (fperm2 a b) x = y).
Proof.
split; last by case=> [[-> ->]|[bx <-]] //; exact: Abs_alpha.
move=> e; have [eab|nab] := eqVneq a b.
  by left; split=> //; apply: (@Abs_inj a); rewrite e eab.
have bx : fresh_for b x.
  have := fresh_for_Abs_same b y; rewrite -e => /fresh_for_Abs [eba|//].
  by rewrite eba eqxx in nab.
right; split=> //; apply: (@Abs_inj b); rewrite -e; apply/esym.
exact: Abs_alpha.
Qed.

(** Equality of abstractions, by swapping with any (or some) name fresh for
    both bodies. *)

Lemma Abs_eq_any a x b y c :
  fresh_for c x -> fresh_for c y ->
  Abs a x = Abs b y <-> rename (fperm2 a c) x = rename (fperm2 b c) y.
Proof.
move=> cx cy; rewrite (Abs_alpha a cx) (Abs_alpha b cy).
by split=> [/Abs_inj|->].
Qed.

Lemma Abs_eq_some a x b y :
  Abs a x = Abs b y <->
  exists c, [/\ fresh_for c x, fresh_for c y &
                rename (fperm2 a c) x = rename (fperm2 b c) y].
Proof.
split=> [e|[c [cx cy]]]; last by rewrite (Abs_eq_any a b cx cy).
have [c _ /fresh_for_pair [cx cy]] := fresh_for_ex fset0 (x, y).
by exists c; split=> //; rewrite -(Abs_eq_any a b cx cy).
Qed.

(** Every abstraction binds a name outside any given finite set. *)

Lemma Abs_fresh_ind N (P : abstr X -> Prop) :
  (forall a x, a \notin N -> P (Abs a x)) -> forall ax, P ax.
Proof.
move=> PA ax; elim/Abs_ind: ax => a x.
have [b bN bx] := fresh_for_ex N x.
by rewrite (Abs_alpha a bx); apply: PA.
Qed.

End Abstraction.

Section DecAbstraction.

Variable X : decNominalOrdType.

Lemma names_Abs a (x : X) : names (Abs a x) = names x `\` fset1 a.
Proof.
rewrite Abs.unlock namesbE names_pair namesnE /abstr_l /=.
by rewrite fsetDUl fsetDv fset0U.
Qed.

End DecAbstraction.

(** ** Concretion *)

Section Concretion.

Variable X : nominalType.

Implicit Types (a b : name) (x y : X) (ax : abstr X) (s : {fperm name}).

Lemma conc_subproof ax b : fresh_for b ax -> exists! y, ax = Abs b y.
Proof.
elim/Abs_ind: ax => a x /fresh_for_Abs bA.
have e0 : Abs a x = Abs b (rename (fperm2 a b) x).
  by case: bA => [->|bx]; [rewrite fperm2xx rename1|exact: Abs_alpha].
exists (rename (fperm2 a b) x); split=> // y e.
by apply: (@Abs_inj _ b); rewrite -e0 e.
Qed.

(** [conc h] is the body of [ax] when its bound name is [b]. *)

Definition conc ax b (h : fresh_for b ax) : X :=
  sval (uchoose (conc_subproof h)).

Lemma concK ax b (h : fresh_for b ax) : Abs b (conc h) = ax.
Proof. by rewrite /conc; case: uchoose => /= y ->. Qed.

Lemma conc_eq ax b (h : fresh_for b ax) y : ax = Abs b y -> conc h = y.
Proof. by move=> e; apply: (@Abs_inj _ b); rewrite concK. Qed.

Lemma concE a x b (h : fresh_for b (Abs a x)) :
  conc h = rename (fperm2 a b) x.
Proof.
apply: conc_eq; case/fresh_for_Abs: (h) => [->|bx].
  by rewrite fperm2xx rename1.
exact: Abs_alpha.
Qed.

Lemma conc_Abs a x (h : fresh_for a (Abs a x)) : conc h = x.
Proof. by rewrite concE fperm2xx rename1. Qed.

Lemma rename_conc s ax b (h : fresh_for b ax)
  (h' : fresh_for (s b) (rename s ax)) :
  rename s (conc h) = conc h'.
Proof. by apply/esym/conc_eq; rewrite -[in LHS](concK h) rename_Abs. Qed.

End Concretion.

(** ** Recursion *)

Section Rec.

Variables (X : nominalType) (Y : renamingType).
Variable f : name -> X -> Y.
Context {f_fs : HasFinSupp f}.

(** The freshness condition for binders. *)

Hypothesis f_fcb : forall a x, fresh_for a f -> fresh_for a (f a x).

Implicit Types (a b : name) (x y : X) (ax : abstr X) (s : {fperm name}).

#[local] Lemma rename_app2 s a x : rename s (f a x) = rename s f (s a) (rename s x).
Proof. by rewrite -renamenE !rename_funE. Qed.

#[local] Lemma f_eq a x b y :
  fresh_for a f -> fresh_for b f -> Abs a x = Abs b y -> f a x = f b y.
Proof.
move=> af bf /Abs_eqP [[<- <-] //|[bx <-]].
have [<-|ba] := eqVneq b a; first by rewrite fperm2xx rename1.
transitivity (rename (fperm2 a b) (f a x)).
  apply/esym/fresh_for_swap; first exact: f_fcb.
  by apply: (fresh_for_app2 bf _ bx); apply/fresh_for_name.
by rewrite rename_app2 fresh_for_swap // fperm2L.
Qed.

Lemma abstr_rec_subproof ax :
  exists! v : Y, forall a x, fresh_for a f -> ax = Abs a x -> v = f a x.
Proof.
have [N fsN] := f_fs; elim/(@Abs_fresh_ind X N): ax => a x aN.
have af : fresh_for a f by exists N.
exists (f a x); split=> [b y bf e|y /(_ a x af erefl) //].
exact: f_eq af bf e.
Qed.

Definition abstr_rec ax : Y := sval (uchoose (abstr_rec_subproof ax)).

Lemma abstr_recE a x : fresh_for a f -> abstr_rec (Abs a x) = f a x.
Proof.
move=> af; rewrite /abstr_rec; case: uchoose => /= y.
exact: (fun yP => yP a x af erefl).
Qed.

Lemma supp_abstr_rec N : supp f N -> supp abstr_rec N.
Proof.
move=> fsN s dis.
have e ax : rename s (abstr_rec ax) = abstr_rec (rename s ax).
  elim/(@Abs_fresh_ind X (N `|` finsupp s)): ax => a x.
  rewrite in_fsetU negb_or => /andP [aN a_s].
  have af : fresh_for a f by exists N.
  have sa : s a = a by apply/finsuppPn.
  by rewrite rename_Abs sa !abstr_recE // rename_app2 (fsN s dis) sa.
by apply: funE => ax; rewrite -[ax](renameKV s) rename_funE e.
Qed.

#[global] Instance abstr_rec_eqvar : Equivariant f -> Equivariant abstr_rec.
Proof. exact: supp_abstr_rec. Qed.

End Rec.

Arguments abstr_rec {X Y} f {f_fs} f_fcb ax.

(** ** Functorial action *)

Section Map.

Variables X Y : nominalType.

Implicit Types (g : X -> Y) (a : name) (x : X).

Definition abstr_map_fun g a x : abstr Y := Abs a (g x).

#[global] Instance abstr_map_fun_eqvar : Equivariant abstr_map_fun.
Proof.
apply/eqvarIf3 => s g a x.
by rewrite /abstr_map_fun rename_Abs rename_funE.
Qed.

Lemma supp_abstr_map_fun g N : supp g N -> supp (abstr_map_fun g) N.
Proof. exact: (app_supp_eqv (f := abstr_map_fun)). Qed.

#[global] Instance abstr_map_fun_fs g {g_fs : HasFinSupp g} :
  HasFinSupp (abstr_map_fun g).
Proof. by have [N fsN] := g_fs; exists N; exact: supp_abstr_map_fun. Qed.

Lemma abstr_map_fcb g a x :
  fresh_for a (abstr_map_fun g) -> fresh_for a (abstr_map_fun g a x).
Proof. by move=> _; exact: fresh_for_Abs_same. Qed.

Definition abstr_map g {g_fs : HasFinSupp g} : abstr X -> abstr Y :=
  abstr_rec (abstr_map_fun g) (@abstr_map_fcb g).

Arguments abstr_map g {g_fs}.

Lemma abstr_mapE g {g_fs : HasFinSupp g} a x :
  fresh_for a g -> abstr_map g (Abs a x) = Abs a (g x).
Proof.
case=> N fsN aN; rewrite /abstr_map abstr_recE //.
by exists N => //; exact: supp_abstr_map_fun.
Qed.

End Map.

Arguments abstr_map {X Y} g {g_fs}.
