From HB Require Import structures.
From mathcomp Require Import boot.
From extructures Require Import ord fset fmap ffun fperm.
From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function name.
From nominal.support Require Import basic function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Freshness

    [fresh_for a x] says that the name [a] is fresh for [x]: some support of
    [x] does not contain [a].  It makes sense for any [renamingType], and
    does not require [names]; when [names] is available, it is equivalent to
    [a \notin names x] ([fresh_forP]).

    - Swapping two names fresh for [x] does not change [x]
      ([fresh_for_swap]), and [N] supports [x] exactly when every name
      outside [N] is fresh for [x] ([supp_fresh_for]).  For nominal types,
      [a] is fresh for [x] exactly when swapping [a] with all but finitely
      many names fixes [x] ([fresh_forE]), and every finite set of names
      can be avoided by a fresh name ([fresh_for_ex]).
    - Freshness is equivariant ([fresh_for_rename], [fresh_for_eqvar]) and
      is preserved by function application ([fresh_for_app],
      [fresh_for_app2]).  Equivariant injective functions preserve and
      reflect it ([fresh_for_eqv_inj], [fresh_for_eqv_inj2]).

    A name is fresh for another exactly when they differ ([fresh_for_name]).
    Lemmas about the freshness of other constructions, such as
    [fresh_for_pair], [fresh_for_bind] or [fresh_for_Restr], are stated next
    to these constructions. *)

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Section Fresh.

Variable T : renamingType.

Implicit Types (a b : name) (x : T) (s : {fperm name}) (N : {fset name}).

Definition fresh_for a x := exists2 N, supp x N & a \notin N.

Lemma fresh_forI N a x : supp x N -> a \notin N -> fresh_for a x.
Proof. by exists N. Qed.

Lemma fresh_for_eqv a x : Equivariant x -> fresh_for a x.
Proof. by move=> eq_x; exists fset0. Qed.

(** Swapping two fresh names has no effect. *)

Lemma fresh_for_swap a b x :
  fresh_for a x -> fresh_for b x -> rename (fperm2 a b) x = x.
Proof.
case=> N1 fs1 aN1 [N2 fs2 bN2]; apply: (supp_supp2 (suppI fs1 fs2)).
- by rewrite in_fsetI (negbTE aN1).
- by rewrite in_fsetI (negbTE bN2) andbF.
Qed.

Lemma supp_fresh_for x N :
  supp x N <-> forall a, a \notin N -> fresh_for a x.
Proof.
split=> [fsN a aN|fresh_N]; first by exists N.
apply: supp2_supp => a b aN bN; apply: fresh_for_swap; exact: fresh_N.
Qed.

Lemma fresh_for_rename s a x :
  fresh_for (s a) (rename s x) <-> fresh_for a x.
Proof.
have h s' a' x' : fresh_for a' x' -> fresh_for (s' a') (rename s' x').
  case=> N fsN aN; exists (s' @` N); first exact: supp_rename.
  by rewrite mem_imfset_inj //; exact: fperm_inj.
by split=> [/(h s^-1)|]; [rewrite fpermK renameK|exact: h].
Qed.

End Fresh.

#[global] Instance fresh_for_eqvar (T : renamingType) :
  Equivariant (@fresh_for T).
Proof.
apply/eqvarIf2 => s a x; rewrite renameT.
exact: esym (PropE (fresh_for_rename s a x)).
Qed.

Lemma fresh_for_app (T S : renamingType) (f : T -> S) a x :
  fresh_for a f -> fresh_for a x -> fresh_for a (f x).
Proof.
case=> N1 fs1 a1 [N2 fs2 a2]; exists (N1 `|` N2).
  by apply: app_supp; [apply: suppS fs1|apply: suppS fs2];
    rewrite ?fsubsetUl ?fsubsetUr.
by rewrite in_fsetU negb_or a1.
Qed.

Lemma fresh_for_app2 (T S R : renamingType) (f : T -> S -> R) a x y :
  fresh_for a f -> fresh_for a x -> fresh_for a y -> fresh_for a (f x y).
Proof. by move=> af ax ay; do 2!apply: fresh_for_app => //. Qed.

Lemma fresh_for_eqv_app (T S : renamingType) (f : T -> S) a x :
  Equivariant f -> fresh_for a x -> fresh_for a (f x).
Proof. by move=> eq_f; apply: fresh_for_app; exact: fresh_for_eqv. Qed.

Lemma fresh_for_eqv_inj (T S : renamingType) (f : T -> S) a x :
  Equivariant f -> injective f -> fresh_for a (f x) <-> fresh_for a x.
Proof.
move=> eq_f inj_f; split; last exact: fresh_for_eqv_app.
by case=> N fsN aN; exists N => //; exact: (app_supp_eqv_inj (f := f)).
Qed.

Lemma fresh_for_eqv_inj2 (T S R : renamingType) (f : T -> S -> R) a x y :
  Equivariant f -> injective2 f ->
  fresh_for a (f x y) <-> fresh_for a x /\ fresh_for a y.
Proof.
move=> eq_f inj_f; split=> [[N fsN aN]|[ax ay]].
  by case: (app_supp2_eqv_inj eq_f inj_f fsN) => ??; split; exists N.
by apply: fresh_for_app2 ax ay; exact: fresh_for_eqv.
Qed.

Section NominalFresh.

Variable T : nominalType.

Implicit Types (a b : name) (x : T) (N : {fset name}).

(** Every value has fresh names outside any finite set. *)

Lemma fresh_for_ex N x : exists2 a, a \notin N & fresh_for a x.
Proof.
have [Nx fsx] := nominalP x; move: (fresh _) (freshP (N `|` Nx)) => a.
by rewrite in_fsetU negb_or => /andP [aN aNx]; exists a => //; exists Nx.
Qed.

(** [a] is fresh for [x] when swapping it with all but finitely many names
    fixes [x]. *)

Lemma fresh_forE a x :
  fresh_for a x <->
  exists N, forall b, b \notin N -> rename (fperm2 a b) x = x.
Proof.
split=> [[N fsN aN]|[N e]].
  by exists N => b bN; apply: fresh_for_swap; exists N.
have [Nx fsx] := nominalP x; move: (fresh _) (freshP (N `|` Nx)) => b.
rewrite in_fsetU negb_or => /andP [bN bNx].
rewrite -(e b bN) -[a in fresh_for a _](fperm2R a b).
by apply/fresh_for_rename; exists Nx.
Qed.

End NominalFresh.

Section DecNominalFresh.

Variable T : decNominalType.

Lemma fresh_forP a (x : T) : reflect (fresh_for a x) (a \notin names x).
Proof.
apply: (iffP idP); first by exists (names x) => //; exact: supp_names.
case=> N /names_fsubsetP /fsubsetP sub aN; apply: contra aN; exact: sub.
Qed.

End DecNominalFresh.

Lemma fresh_for_name (a b : name) : fresh_for a b <-> a != b.
Proof.
split=> [/fresh_forP|ab]; first by rewrite namesnE in_fset1.
by apply/fresh_forP; rewrite namesnE in_fset1.
Qed.
