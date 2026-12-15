From Stdlib Require Import Logic.FunctionalExtensionality.
From Stdlib Require Import Logic.PropExtensionality.
From Stdlib Require Import Logic.Description.
From Stdlib Require Import RelationClasses.

From mathcomp Require Import ssreflect ssrfun ssrbool.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma PropE P Q : (P <-> Q) -> P = Q.
Proof. exact: propositional_extensionality. Qed.

Lemma PropI (P : Prop) (p q : P) : p = q.
Proof. exact: proof_irrelevance. Qed.

Lemma funE (A : Type) (B : A -> Type) (f g : forall x, B x) :
  (forall x, f x = g x) -> f = g.
Proof. exact: functional_extensionality_dep. Qed.

Lemma uchoose (A : Type) (P : A -> Prop) : (exists! x, P x) -> {x : A | P x}.
Proof. exact: constructive_definite_description. Qed.

(* TODO: Find a better name for this *)
Lemma uchoose_alt (A : Type) (P : A -> Prop) :
  (exists x, P x) ->
  (forall x y, P x -> P y -> x = y) ->
  {x : A | P x}.
Proof.
move=> ex un; apply: uchoose; case: ex => x Px.
exists x; split => // ?; exact: un.
Qed.

Lemma memE (T : Type) (p q : mem_pred T) :
  (forall x, in_mem x p = in_mem x q) ->
  p = q.
Proof.
case: p q => [p] [q] e; congr Mem; apply/funE => x.
exact: (e x).
Qed.

(** * Quotients

    A generic quotient of a type [T] by a relation [R], following "Quotients
    in Coq" (Poleiro, 2019).  An element of [quot R] is a predicate on [T]
    that is the equivalence class [R x] of some [x].  Every element is a
    class ([quotP]).  The properties of [R] are taken from the standard
    [Reflexive] and [Equivalence] classes.  When [R] is reflexive, functions
    that respect [R] lift to the quotient by unique choice ([quot_rec]); when
    it is an equivalence, [Quot x = Quot y] is equivalent to [R x y]
    ([QuotE]), and dependent functions lift as well ([quot_rect]).  The
    eliminators do not compute: they satisfy their equations only
    propositionally ([quot_rectE], [quot_recE]). *)

Section Quotient.

Variables (T : Type) (R : T -> T -> Prop).

Record quot := Quot_ {
  quot_class : T -> Prop;
  _ : exists x, quot_class = R x;
}.

Definition Quot (x : T) : quot := @Quot_ (R x) (ex_intro _ x erefl).

Lemma quot_classE P Q pP pQ : P = Q -> @Quot_ P pP = @Quot_ Q pQ.
Proof. by move=> e; subst Q; congr Quot_; exact: PropI. Qed.

Lemma quotP q : exists x, Quot x = q.
Proof. by case: q => P [x e]; exists x; apply: quot_classE. Qed.

Lemma quot_ind (P : quot -> Prop) : (forall x, P (Quot x)) -> forall q, P q.
Proof. by move=> PQ q; case: (quotP q) => x <-. Qed.

Section Reflexive.

Context {R_refl : Reflexive R}.

Lemma Quot_inj x y : Quot x = Quot y -> R x y.
Proof. by move=> /(congr1 quot_class) /= ->; exact: R_refl. Qed.

Section Rec.

Variable S : Type.
Variable f : T -> S.
Hypothesis fP : forall x y, R x y -> f x = f y.

Lemma quot_rec_subproof q : exists! a, exists2 x, Quot x = q & a = f x.
Proof.
case: (quotP q) => x e; exists (f x); split; first by exists x.
by move=> _ [y e' ->]; apply: fP; apply: Quot_inj; rewrite e e'.
Qed.

Definition quot_rec q : S := sval (uchoose (quot_rec_subproof q)).

Lemma quot_recE x : quot_rec (Quot x) = f x.
Proof.
rewrite /quot_rec; case: uchoose => a [y e ea] /=; rewrite {a}ea.
by apply: fP; apply: Quot_inj.
Qed.

End Rec.

End Reflexive.

Context {R_equiv : Equivalence R}.

Lemma eq_Quot x y : R x y -> Quot x = Quot y.
Proof.
move=> xy; apply: quot_classE; apply: funE => z; apply: PropE.
by split=> ?; [apply: transitivity (symmetry xy) _|apply: transitivity xy _].
Qed.

Lemma QuotE x y : Quot x = Quot y <-> R x y.
Proof. by split; [exact: Quot_inj|exact: eq_Quot]. Qed.

Section Rect.

Variable S : quot -> Type.
Variable f : forall x, S (Quot x).
Hypothesis fP : forall x y (xy : R x y),
  eq_rect _ S (f x) _ (eq_Quot xy) = f y.

Lemma quot_rect_subproof q :
  exists! a : S q, exists x (e : Quot x = q), a = eq_rect _ S (f x) _ e.
Proof.
case: (quotP q) => x e; exists (eq_rect _ S (f x) _ e).
split; first by exists x, e.
move=> _ [y [e' ->]].
have yx : R y x by apply/QuotE; rewrite e e'.
rewrite -(fP yx) (_ : e' = eq_trans (eq_Quot yx) e); first exact: PropI.
by case: q / e {e'}.
Qed.

Definition quot_rect q : S q := sval (uchoose (quot_rect_subproof q)).

Lemma quot_rectE x : quot_rect (Quot x) = f x.
Proof.
rewrite /quot_rect; case: uchoose => a [y [e ea]] /=; rewrite {a}ea.
have xy : R y x by apply/QuotE.
by rewrite -(fP xy); congr eq_rect; exact: PropI.
Qed.

End Rect.

End Quotient.

Arguments Quot {T R} x.
Arguments quotP {T R} q.
Arguments quot_ind {T R} P _ q.
Arguments Quot_inj {T R R_refl x y}.
Arguments quot_rec {T R R_refl S f} fP q.
Arguments quot_rect {T R R_equiv S f} fP q.
Arguments eq_Quot {T R R_equiv x y}.
Arguments QuotE {T R R_equiv x y}.
