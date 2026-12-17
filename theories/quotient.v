From Stdlib Require Import RelationClasses.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice.

From extructures Require Import ord fset fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function.
From nominal.support Require Import basic function fresh.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Nominal quotients

    This file equips the quotients of [axioms.v] with nominal structure.
    An equivariant equivalence relation ([eqvar_equiv T]) on a renaming type
    [T] bundles a relation with its [Equivalence] and [Equivariant]
    instances.  Declaring it canonical, as in

    <<
    Canonical R_eqv := EqvarEquiv R.
    >>

    makes [quot R] a renaming type, which is nominal when [T] is ([Quot]
    preserves supports).  These quotients need not have decidable equality.

    When [T] is a [choiceType] and [R] is decided by a boolean relation,
    every class has a canonical representative [qrepr], which is a section of
    [Quot] ([qreprK]).  The quotient then inherits the equality, choice and
    order structures of [T] via [can_type qreprK]. *)

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

(** The relation is the key for canonical structure inference: the nominal
    instances below apply to [quot R] whenever [R] has a canonical
    [eqvar_equiv].  Its fields are found by instance inference. *)

Record eqvar_equiv (T : renamingType) := EqvarEquiv {
  eqv_rel :> T -> T -> Prop;
  eqv_equiv : Equivalence eqv_rel;
  eqv_eqvar : Equivariant eqv_rel;
}.

Arguments EqvarEquiv {T} eqv_rel {eqv_equiv eqv_eqvar}.

#[export] Existing Instance eqv_equiv.
#[export] Existing Instance eqv_eqvar.

(** Equivariance of a relation follows from preservation by renaming. *)

Lemma eqvar_relI (T : renamingType) (R : T -> T -> Prop) :
  (forall s x y, R x y -> R (rename s x) (rename s y)) -> Equivariant R.
Proof.
move=> e; apply: eqvarIf2 => s x y; rewrite renameT; apply: PropE; split.
  exact: e.
by move=> /(e s^-1); rewrite !renameK.
Qed.

Lemma eqv_rename (T : renamingType) (R : eqvar_equiv T) s x y :
  R x y -> R (rename s x) (rename s y).
Proof. by rewrite -(rename_funEV2 (eqv_eqvar R)) renameT. Qed.

Section QuotRenaming.

Variables (T : renamingType) (R : eqvar_equiv T).

Implicit Types (x y : T) (q : quot R) (s : {fperm name}).

Lemma quot_rename_subproof s x y :
  R x y -> Quot (rename s x) = Quot (rename s y) :> quot R.
Proof. by move=> xy; apply/eq_Quot/eqv_rename. Qed.

Definition quot_rename s : quot R -> quot R :=
  quot_rec (@quot_rename_subproof s).

HB.instance Definition _ := hasRenaming.Build (quot R) quot_rename.

Lemma rename_Quot s x : rename s (Quot x : quot R) = Quot (rename s x).
Proof. exact: quot_recE. Qed.

Lemma quot_rename1 : ren_left_id (quot R).
Proof. by elim/(@quot_ind _ R) => x; rewrite rename_Quot rename1. Qed.

Lemma quot_renameA : ren_associative (quot R).
Proof.
by move=> s1 s2; elim/(@quot_ind _ R) => x; rewrite !rename_Quot renameA.
Qed.

HB.instance Definition _ :=
  isRenaming.Build (quot R) quot_rename1 quot_renameA.

#[export] Instance Quot_eqvar : Equivariant (@Quot _ R).
Proof. by apply/eqvarIf => s x; rewrite rename_Quot. Qed.

Lemma supp_Quot x N : supp x N -> supp (Quot x : quot R) N.
Proof. by move=> fs_x s dis; rewrite rename_Quot fs_x. Qed.

Lemma fresh_for_Quot a x : fresh_for a x -> fresh_for a (Quot x : quot R).
Proof. by case=> N fsN aN; exists N => //; exact: supp_Quot. Qed.

(** Equivariant functions that respect [R] lift to equivariant functions. *)

#[export] Instance quot_rec_eqvar (S : renamingType) (f : T -> S)
    (fP : forall x y, R x y -> f x = f y) :
  Equivariant f -> Equivariant (quot_rec fP).
Proof.
move=> eq_f; apply/eqvarIf => s; elim/(@quot_ind _ R) => x.
by rewrite rename_Quot !quot_recE (rename_funEV eq_f).
Qed.

End QuotRenaming.

Section QuotNominal.

Variables (T : nominalType) (R : eqvar_equiv T).

Lemma quot_nominalP (q : quot R) : exists N, supp q N.
Proof.
elim/(@quot_ind _ R): q => x; have [N fs_x] := nominalP x.
by exists N; apply: supp_Quot.
Qed.

HB.instance Definition _ := Renaming_isNominal.Build (quot R) quot_nominalP.

End QuotNominal.

(** ** Quotients by decidable relations *)

Section DecQuot.

Variables (T : choiceType) (R : T -> T -> Prop) (e : rel T).
Context {R_equiv : Equivalence R}.
Hypothesis eP : forall x y, reflect (R x y) (e x y).

Let canon_ex x : exists y, e x y.
Proof. by exists x; apply/eP; reflexivity. Qed.

Definition canon x : T := xchoose (canon_ex x).

Lemma canonP x : R x (canon x).
Proof. exact/eP/(xchooseP (canon_ex x)). Qed.

Lemma canon_eq x y : R x y -> canon x = canon y.
Proof.
move=> xy; apply: eq_xchoose => z; apply/eP/eP => [xz|yz].
  exact: transitivity (symmetry xy) xz.
exact: transitivity xy yz.
Qed.

Definition qrepr : quot R -> T := quot_rec canon_eq.

Lemma qreprE x : qrepr (Quot x) = canon x.
Proof. exact: quot_recE. Qed.

Lemma qreprK : cancel qrepr Quot.
Proof.
by elim/(@quot_ind _ R) => x; rewrite qreprE; apply/esym/eq_Quot/canonP.
Qed.

End DecQuot.

Arguments qrepr {T R e R_equiv} eP q.
Arguments qreprE {T R e R_equiv} eP x.
Arguments qreprK {T R e R_equiv} eP x.
