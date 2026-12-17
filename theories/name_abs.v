From HB Require Import structures.

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype choice.

From deriving Require Import deriving.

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

    - [name_abs X] is the set of abstractions [Abs a x] of a name [a] in a value
      [x].  It is a record wrapping [bound] over [name * X], with [a] as the
      bound name, so that it does not unfold to [bound].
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
      fresh_for a (f a x)]) induces [name_abs_rec] with
      [name_abs_rec (Abs a x) = f a x] for [a] fresh for [f]
      ([name_abs_recE]).  [name_abs_map] is the functorial action of
      [name_abs] on finitely supported functions ([name_abs_mapE]).

    When [X] is a [decNominalOrdType], so is [name_abs X], and [names (Abs a x)
    = names x `\` fset1 a] ([names_Abs]). *)

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

(** ** Abstractions *)

Definition name_abs_l (X : nominalType) (p : name * X) : {fset name} :=
  fset1 p.1.

#[global] Instance name_abs_l_eqvar (X : nominalType) :
  Equivariant (@name_abs_l X).
Proof.
by apply/eqvarIf => s [a x]; rewrite /name_abs_l renamefsE imfset_fset1.
Qed.

Record name_abs (X : nominalType) :=
  NameAbs { name_abs_val : bound (@name_abs_l X) }.

Arguments NameAbs {X} name_abs_val.
Arguments name_abs_val {X} _.

HB.lock Definition name_abs_rename (X : nominalType) (s : {fperm name})
    (ax : name_abs X) : name_abs X :=
  NameAbs (rename s (name_abs_val ax)).

Section NameAbsNominal.

Variable X : nominalType.

Implicit Types (a : name) (b : bound (@name_abs_l X)) (ax : name_abs X).
Implicit Types (s : {fperm name}) (N : {fset name}).

HB.instance Definition _ := hasRenaming.Build (name_abs X) (@name_abs_rename X).

Lemma rename_NameAbs s b : rename s (NameAbs b) = NameAbs (rename s b).
Proof. by rewrite /rename /= name_abs_rename.unlock. Qed.

Lemma name_abs_rename1 : ren_left_id (name_abs X).
Proof. by case=> b; rewrite rename_NameAbs rename1. Qed.

Lemma name_abs_renameA : ren_associative (name_abs X).
Proof. by move=> s1 s2 [b]; rewrite !rename_NameAbs renameA. Qed.

HB.instance Definition _ :=
  isRenaming.Build (name_abs X) name_abs_rename1 name_abs_renameA.

Lemma name_abs_nominalP ax : exists N, supp ax N.
Proof.
case: ax => b; have [N fsN] := nominalP b; exists N => s dis.
by rewrite rename_NameAbs fsN.
Qed.

HB.instance Definition _ :=
  Renaming_isNominal.Build (name_abs X) name_abs_nominalP.

#[global] Instance NameAbs_eqvar : Equivariant (@NameAbs X).
Proof. by apply/eqvarIf => s b; rewrite rename_NameAbs. Qed.

Lemma NameAbs_inj : injective (@NameAbs X).
Proof. by move=> ?? []. Qed.

Lemma name_abs_valK : cancel (@name_abs_val X) NameAbs.
Proof. by case. Qed.

Lemma supp_NameAbs b N : supp (NameAbs b) N = supp b N.
Proof.
apply: PropE; split=> fs s /fs; first by rewrite rename_NameAbs => -[].
by rewrite rename_NameAbs => ->.
Qed.

Lemma fresh_for_NameAbs a b : fresh_for a (NameAbs b) <-> fresh_for a b.
Proof. by split=> -[N fsN aN]; exists N; rewrite ?supp_NameAbs in fsN *. Qed.

End NameAbsNominal.

HB.lock Definition name_abs_names (X : decNominalOrdType) (ax : name_abs X) :=
  names (name_abs_val ax).

Section NameAbsDecNominal.

Variable X : decNominalOrdType.

Implicit Types (b : bound (@name_abs_l X)) (ax : name_abs X).

HB.instance Definition _ :=
  Equality.copy (name_abs X) (can_type (@name_abs_valK X)).
HB.instance Definition _ :=
  Choice.copy (name_abs X) (can_type (@name_abs_valK X)).
HB.instance Definition _ : hasOrd (name_abs X) := CanHasOrd (@name_abs_valK X).

Lemma name_abs_namesP ax : minsupp ax (name_abs_names ax).
Proof.
case: ax => b; rewrite name_abs_names.unlock /=; have [fsb lbb] := namesP b.
by split=> [|N']; rewrite supp_NameAbs //; exact: lbb.
Qed.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build (name_abs X) name_abs_namesP.

Lemma names_NameAbs b : names (NameAbs b) = names b.
Proof.
by rewrite -[LHS]/(name_abs_names (NameAbs b)) name_abs_names.unlock.
Qed.

End NameAbsDecNominal.

HB.lock Definition Abs (X : nominalType) (a : name) (x : X) : name_abs X :=
  NameAbs (bind (a, x)).

Section Abstraction.

Variable X : nominalType.

Implicit Types (a b c : name) (x y : X) (ax : name_abs X).
Implicit Types (s : {fperm name}) (N : {fset name}).

Lemma rename_Abs s a x : rename s (Abs a x) = Abs (s a) (rename s x).
Proof. by rewrite Abs.unlock rename_NameAbs rename_bind renamepE. Qed.

#[global] Instance Abs_eqvar : Equivariant (@Abs X).
Proof. by apply/eqvarIf2 => s a x; rewrite rename_Abs. Qed.

Lemma Abs_ind (P : name_abs X -> Prop) :
  (forall a x, P (Abs a x)) -> forall ax, P ax.
Proof.
move=> PA [b]; elim/bound_ind: b => -[a x].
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
move=> /(supp_pair (a := a)) /(supp_bind (l := @name_abs_l X)).
rewrite Abs.unlock supp_NameAbs; apply: suppS; apply/fsubsetP => n.
by rewrite /name_abs_l /= !in_fsetD in_fset1U in_fset1; case: eqP.
Qed.

Lemma Abs_inj a : injective (@Abs X a).
Proof.
move=> x y; rewrite Abs.unlock => -[] /bindE [s [N [fsN dis]]].
rewrite renamepE /= renamenE => -[sa <-].
have dis' : finsupp s `#` N.
  apply/fdisjointP => n ns; apply/negP => nN.
  have na : n != a.
    by apply/eqP => ena; rewrite ena mem_finsupp sa eqxx in ns.
  move/fdisjointP/(_ n ns): dis.
  by rewrite /name_abs_l /= in_fsetD in_fset1 na nN.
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
- move/fresh_for_NameAbs.
  case/fresh_for_bind => [|/fresh_for_pair [_ bx]]; last by right.
  by rewrite /name_abs_l /= in_fset1 => /eqP ->; left.
- move=> h; apply/fresh_for_NameAbs/fresh_for_bind.
  rewrite /name_abs_l /= in_fset1.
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

Lemma Abs_fresh_ind N (P : name_abs X -> Prop) :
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
rewrite Abs.unlock names_NameAbs namesbE names_pair namesnE /name_abs_l /=.
by rewrite fsetDUl fsetDv fset0U.
Qed.

End DecAbstraction.

(** ** Concretion *)

Section Concretion.

Variable X : nominalType.

Implicit Types (a b : name) (x y : X) (ax : name_abs X) (s : {fperm name}).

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

Implicit Types (a b : name) (x y : X) (ax : name_abs X) (s : {fperm name}).

#[local] Lemma rename_app2 s a x :
  rename s (f a x) = rename s f (s a) (rename s x).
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

Lemma name_abs_rec_subproof ax :
  exists! v : Y, forall a x, fresh_for a f -> ax = Abs a x -> v = f a x.
Proof.
have [N fsN] := f_fs; elim/(@Abs_fresh_ind X N): ax => a x aN.
have af : fresh_for a f by exists N.
exists (f a x); split=> [b y bf e|y /(_ a x af erefl) //].
exact: f_eq af bf e.
Qed.

Definition name_abs_rec ax : Y := sval (uchoose (name_abs_rec_subproof ax)).

Lemma name_abs_recE a x : fresh_for a f -> name_abs_rec (Abs a x) = f a x.
Proof.
move=> af; rewrite /name_abs_rec; case: uchoose => /= y.
exact: (fun yP => yP a x af erefl).
Qed.

Lemma supp_name_abs_rec N : supp f N -> supp name_abs_rec N.
Proof.
move=> fsN s dis.
have e ax : rename s (name_abs_rec ax) = name_abs_rec (rename s ax).
  elim/(@Abs_fresh_ind X (N `|` finsupp s)): ax => a x.
  rewrite in_fsetU negb_or => /andP [aN a_s].
  have af : fresh_for a f by exists N.
  have sa : s a = a by apply/finsuppPn.
  by rewrite rename_Abs sa !name_abs_recE // rename_app2 (fsN s dis) sa.
by apply: funE => ax; rewrite -[ax](renameKV s) rename_funE e.
Qed.

#[global] Instance name_abs_rec_eqvar :
  Equivariant f -> Equivariant name_abs_rec.
Proof. exact: supp_name_abs_rec. Qed.

End Rec.

Arguments name_abs_rec {X Y} f {f_fs} f_fcb ax.

(** ** Functorial action *)

Section Map.

Variables X Y : nominalType.

Implicit Types (g : X -> Y) (a : name) (x : X).

Definition name_abs_map_fun g a x : name_abs Y := Abs a (g x).

#[global] Instance name_abs_map_fun_eqvar : Equivariant name_abs_map_fun.
Proof.
apply/eqvarIf3 => s g a x.
by rewrite /name_abs_map_fun rename_Abs rename_funE.
Qed.

Lemma supp_name_abs_map_fun g N : supp g N -> supp (name_abs_map_fun g) N.
Proof. exact: (app_supp_eqv (f := name_abs_map_fun)). Qed.

#[global] Instance name_abs_map_fun_fs g {g_fs : HasFinSupp g} :
  HasFinSupp (name_abs_map_fun g).
Proof. by have [N fsN] := g_fs; exists N; exact: supp_name_abs_map_fun. Qed.

Lemma name_abs_map_fcb g a x :
  fresh_for a (name_abs_map_fun g) -> fresh_for a (name_abs_map_fun g a x).
Proof. by move=> _; exact: fresh_for_Abs_same. Qed.

Definition name_abs_map g {g_fs : HasFinSupp g} : name_abs X -> name_abs Y :=
  name_abs_rec (name_abs_map_fun g) (@name_abs_map_fcb g).

Arguments name_abs_map g {g_fs}.

Lemma name_abs_mapE g {g_fs : HasFinSupp g} a x :
  fresh_for a g -> name_abs_map g (Abs a x) = Abs a (g x).
Proof.
case=> N fsN aN; rewrite /name_abs_map name_abs_recE //.
by exists N => //; exact: supp_name_abs_map_fun.
Qed.

End Map.

Arguments name_abs_map {X Y} g {g_fs}.
