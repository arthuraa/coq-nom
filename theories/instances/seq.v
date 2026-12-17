From Stdlib Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function prod mem option.
From nominal.support Require Import basic function infer more fresh.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section SeqRenamingType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : renamingType.
Implicit Type (xs : seq T).

HB.instance Definition _ :=
  hasRenaming.Build (seq T) (fun s xs => map (rename s) xs).

Lemma renamesE s xs : rename s xs = map (rename s) xs.
Proof. by []. Qed.

Lemma seq_rename1 : ren_left_id (seq T).
Proof.
move=> xs; rewrite renamesE -[RHS]map_id; apply: eq_map => x.
by rewrite rename1.
Qed.

Lemma seq_renameA : ren_associative (seq T).
Proof.
by move=> ???; rewrite renamesE -map_comp (eq_map (@renameA T _ _)).
Qed.

#[hnf]
HB.instance Definition _ :=
  isRenaming.Build (seq T) seq_rename1 seq_renameA.

Global Instance nil_eqvar : Equivariant (@nil T).
Proof. solve_equivariant. Qed.

Global Instance cons_eqvar : Equivariant (@cons T).
Proof. solve_equivariant. Qed.

Global Instance nth_eqvar : Equivariant (@nth T).
Proof.
apply/eqvarIf3 => s d xs n; rewrite !renamesE.
have [in_xs|nin] := boolP (n < size xs); first by rewrite (nth_map d).
by rewrite -leqNgt in nin; rewrite 2?nth_default // size_map.
Qed.

Global Instance cat_eqvar : Equivariant (@cat T).
Proof. by apply/eqvarIf2=> s xs ys; rewrite 2!renamesE -map_cat. Qed.

Global Instance size_eqvar : Equivariant (@size T).
Proof. by apply/eqvarIf=> s xs; rewrite renamesE size_map. Qed.

Global Instance ncons_eqvar : Equivariant (@ncons T).
Proof. solve_equivariant. Qed.

Global Instance nseq_eqvar: Equivariant (@nseq T).
Proof. solve_equivariant. Qed.

Global Instance take_eqvar : Equivariant (@take T).
Proof.
by apply/eqvarIf2=> s k xs; rewrite renameT renamesE -map_take.
Qed.

Global Instance drop_eqvar : Equivariant (@drop T).
Proof.
by apply/eqvarIf2=> s k xs; rewrite renameT renamesE -map_drop.
Qed.

End SeqRenamingType.

Lemma fresh_for_nil (T : renamingType) a : fresh_for a (@nil T).
Proof. exact: fresh_for_eqv. Qed.

Lemma fresh_for_cons (T : renamingType) a (x : T) xs :
  fresh_for a (x :: xs) <-> fresh_for a x /\ fresh_for a xs.
Proof.
by apply: fresh_for_eqv_inj2 => ???? [-> ->].
Qed.

HB.instance Definition _ (T : renamingOrdType) :=
  Renaming.on (seq T).

Section SeqNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.
Implicit Type (xs : seq T).

Lemma seq_renameP xs : exists N, supp xs N.
elim: xs => [|x xs IH]; first by exists fset0.
apply: app_has_supp2_eqv => //; exact: nominalP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Renaming_isNominal.Build (seq T) seq_renameP.

End SeqNominalType.

HB.instance Definition _ (T : nominalOrdType) :=
  Nominal.on (seq T).

Section SeqDecNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalType.
Implicit Type (xs : seq T).

Definition seq_names xs := \bigcup_(x <- xs) names x.

Lemma seq_namesP xs : minsupp xs (seq_names xs).
Proof.
rewrite /seq_names; elim: xs => [|x xs IH] //=.
  by rewrite big_nil; apply: minsupp0.
rewrite big_cons; apply: app_minsupp2_eqv => [???? []||] //.
exact: namesP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (seq T) seq_namesP.

Lemma namessE xs :
  names xs = foldr fsetU fset0 [seq names x | x <- xs].
Proof.
rewrite {1}/names /= /seq_names; elim: xs=> [|x xs IH].
  by rewrite big_nil.
by rewrite big_cons IH.
Qed.

Lemma namess1 x xs : names (x :: xs) = names x `|` names xs.
Proof. by rewrite 2!namessE. Qed.

End SeqDecNominalType.

Global Instance mem_seq_eqvar (T : decNominalOrdType) :
  Equivariant (@mem _ (seq_predType T)).
Proof.
apply/eqvarIf=> /= s xs; apply/memER=> /= x.
rewrite mem_map //; exact: @rename_inj.
Qed.

Lemma namessP (T : decNominalOrdType) n (xs : seq T) :
  reflect (exists2 x, x \in xs & n \in names x) (n \in names xs).
Proof.
rewrite {2}/names/=/seq_names; apply/(iffP idP).
  rewrite big_tnth=> /bigcupP [i _]; eexists; eauto.
  exact/mem_tnth.
move=> [x /(tnthP (in_tuple xs)) [i {x}->]].
by rewrite big_tnth; move: n; apply/fsubsetP/bigcup_sup.
Qed.

Lemma names_nseq (T : decNominalOrdType) k (x : T) :
  names (nseq k x) = if 0 < k then names x else fset0.
Proof.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP=> n.
  by case/namessP=> [x' /nseqP [-> ->]].
case: ifP=> gt_0; last by rewrite in_fset0.
move=> n_x; apply/namessP; exists x=> //.
by apply/nseqP; split.
Qed.

Global Instance map_eqvar (T S : renamingType) : Equivariant (@map T S).
Proof.
apply/eqvarIf2=> s f xs; rewrite renamesE -map_comp.
by elim: xs => [|x xs IH] //=; rewrite rename_funE IH.
Qed.

Global Instance pmap_eqvar (T S : renamingType) : Equivariant (@pmap T S).
Proof.
apply/eqvarIf2 => /= s f; elim=> [|x xs IH] //=; solve_rename_eq.
Qed.
