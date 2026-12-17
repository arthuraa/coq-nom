From Stdlib Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap fperm.

From nominal Require Import axioms name structures.
From nominal.support Require Import basic function infer fresh.
From nominal.instances Require Import function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section ProdRenamingType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : renamingType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

HB.instance Definition _ :=
  hasRenaming.Build (T * S)%type (fun s p => (rename s p.1, rename s p.2)).

Lemma renamepE s p : rename s p = (rename s p.1, rename s p.2).
Proof. by []. Qed.

Lemma prod_rename1 : ren_left_id (T * S).
Proof. by case=> ??; rewrite renamepE /= !rename1. Qed.

Lemma prod_renameA : ren_associative (T * S).
Proof. by move=> ?? [??] /=; rewrite renamepE !renameA. Qed.

#[hnf]
HB.instance Definition _ :=
  isRenaming.Build (T * S)%type prod_rename1 prod_renameA.

#[global]
Instance pair_equivariant : Equivariant (@pair T S).
Proof. solve_equivariant. Qed.

#[global]
Instance fst_equivariant : Equivariant (@fst T S).
Proof. solve_equivariant. Qed.

#[global]
Instance snd_equivariant : Equivariant (@snd T S).
Proof. solve_equivariant. Qed.

End ProdRenamingType.

Lemma fresh_for_pair (T S : renamingType) a (x : T) (y : S) :
  fresh_for a (x, y) <-> fresh_for a x /\ fresh_for a y.
Proof.
by apply: fresh_for_eqv_inj2 => ???? [-> ->].
Qed.

HB.instance Definition _ (T S : renamingOrdType) :=
  Renaming.on (T * S)%type .

Section ProdNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : nominalType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

Lemma prod_nominalP p : exists N, supp p N.
Proof.
case: p => x y; apply: app_has_supp2_eqv; exact: nominalP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Renaming_isNominal.Build (T * S)%type prod_nominalP.

End ProdNominalType.

HB.instance Definition _ (T S : nominalOrdType) :=
  Nominal.on (T * S)%type.

Section ProdDecNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : decNominalType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

Definition prod_names p := names p.1 `|` names p.2.

Lemma prod_namesP p : minsupp p (prod_names p).
Proof.
case: p => x y; apply: app_minsupp2_eqv; do ?[apply: namesP].
by move=> ???? [].
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (T * S)%type prod_namesP.

Lemma namespE p : names p = names p.1 `|` names p.2.
Proof. by []. Qed.

Lemma names_pair (x : T) (y : S) : names (x, y) = names x `|` names y.
Proof. by []. Qed.

End ProdDecNominalType.

#[export]
Hint Rewrite names_pair : nominal_names.

HB.instance Definition _ (T S : decNominalOrdType) :=
  DecNominal.on (T * S)%type.
