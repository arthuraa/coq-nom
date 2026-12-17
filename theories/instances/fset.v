From Stdlib Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial name function mem prod seq.
From nominal.instances Require Import transfer.
From nominal.support Require Import basic function more infer fresh.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section FSetRenamingType.

Variable T : renamingOrdType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Type (X : {fset T}) (x y : T).

HB.instance Definition _ :=
  hasRenaming.Build (FSet.fset_type T) (fun s X => rename s @` X).

Lemma renamefsE s X : rename s X = rename s @` X.
Proof. by []. Qed.

Lemma fset_rename1 : ren_left_id {fset T}.
Proof.
by move=> X; rewrite renamefsE -[RHS]imfset_id; apply/eq_imfset/rename1.
Qed.

Lemma fset_renameA : ren_associative {fset T}.
Proof.
by move=> ???; rewrite renamefsE -imfset_comp /=; apply/eq_imfset/renameA.
Qed.

#[hnf]
HB.instance Definition _ :=
  isRenaming.Build (FSet.fset_type T) fset_rename1 fset_renameA.
#[hnf]
HB.instance Definition _ :=
  Renaming.copy {fset T} (FSet.fset_type T).

Lemma eq_fsetR s X Y :
  (forall x, (x \in X) = (rename s x \in Y)) ->
  rename s X = Y.
Proof.
move=> e; apply/eq_fset=> x.
by rewrite (mem_imfset_can _ _ (renameK s) (renameKV s)) e renameKV.
Qed.

Global Instance fset0_eqvar : Equivariant (@fset0 T).
Proof. move=> s _; exact: imfset0. Qed.

Global Instance fset1_eqvar : Equivariant (@fset1 T).
Proof. by apply/eqvarIf => s x; rewrite -imfset_fset1. Qed.

Global Instance fsetU_eqvar : Equivariant (@fsetU T).
Proof. by apply/eqvarIf2=> s X Y; rewrite -imfsetU. Qed.

Global Instance fsetI_eqvar : Equivariant (@fsetI T).
Proof.
apply/eqvarIf2=> s X Y; rewrite -imfsetI // => ????; exact: rename_inj.
Qed.

Global Instance fsetD_eqvar : Equivariant (@fsetD T).
Proof.
apply/eqvarIf2=> s X Y; apply/eq_fset=> x.
by rewrite !(mem_imfset_can _ _ (renameK s) (renameKV s), in_fsetD).
Qed.

Global Instance fsubset_eqvar : Equivariant (@fsubset T).
Proof. solve_equivariant. Qed.

Global Instance fdisjoint_eqvar : Equivariant (@fdisjoint T).
Proof. solve_equivariant. Qed.

Global Instance mem_fset_eqvar : Equivariant (@mem _ (fset_predType T)).
Proof.
apply/eqvarIf=> /= s X; apply/memER => /= x.
rewrite renamefsE mem_imfset_inj //; exact: @rename_inj.
Qed.

Global Instance fset_eqvar : Equivariant (@fset T).
Proof.
apply/eqvarIf=> /= s; elim=> //= [|x xs IH].
- rewrite -fset0E; solve_rename_eq.
- rewrite renamesE map_cons -renamesE !fset_cons; solve_rename_eq.
Qed.

End FSetRenamingType.

Global Instance imfset_eqvar {T S : renamingOrdType} :
  Equivariant (@imfset T S).
Proof.
apply/eqvarIf2 => /= s f X.
rewrite !renamefsE -!imfset_comp; apply: eq_imfset => x.
by rewrite /= rename_funE.
Qed.

(* TODO: Find a better name/move? *)
Lemma minsupp_eqv (T : renamingType) (ns : T -> {fset name}) x :
  Equivariant ns ->
  supp x (ns x) ->
  minsupp x (ns x).
Proof.
move=> eqv_ns fs_x; apply: supp_lb2_minsupp => //.
move=> n1 n2 n1_x <-; set s : {fperm name} := fperm2 n1 n2.
have <- : rename s (ns x) = ns (rename s x) by solve_rename_eq.
by rewrite -[x in x \in _](fperm2L n1 n2); apply/imfsetP; exists n1.
Qed.

Section MoreFSet.

Variable T : decNominalType.
Implicit Types x : T.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Global Instance names_eqvar : Equivariant (@names T).
Proof.
have ns s x : names (rename s x) `<=` rename s (names x).
  apply/names_fsubsetP; apply: supp_rename; exact: supp_names.
apply/eqvarIf => s x; apply/eqP; rewrite eqEfsubset ns andbT.
rewrite -[X in fsubset _ X](imfsetK (renameKV s)) imfsetS //.
by rewrite -[in X in fsubset X _](renameK s x) ns.
Qed.

End MoreFSet.

Section FSetNominalOrdType.

Variable T : nominalOrdType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Type (X : {fset T}) (x y : T).

#[hnf]
HB.instance Definition _ :=
  CanIsNominal.Build (FSet.fset_type T) _ (@fsvalK T).
#[hnf]
HB.instance Definition _ :=
  Nominal.copy {fset T} (FSet.fset_type T).

End FSetNominalOrdType.

Section FSetDecNominalOrdType.
Variable T : decNominalOrdType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Type (X : {fset T}) (x y : T).

Definition fset_names X := names (val X).

#[local]
Instance fset_names_eqvar : Equivariant fset_names.
Proof.
rewrite /fset_names; apply/eqvarIf=> /= s X.
have e1 x : (x \in X) = (rename s x \in rename s X).
  rewrite -[LHS](renameT s); solve_rename_eq.
have e2 n x : (n \in names x) = (rename s n \in names (rename s x)).
  rewrite -[LHS](renameT s); solve_rename_eq.
apply/eq_fsetR=> /= n; apply/(sameP idP)/(iffP idP); last first.
- case/bigcupP=> x x_X _ n_x; apply/bigcupP.
  by exists (rename s x); rewrite // -?e1 // -e2.
- case/bigcupP=> _ /imfsetP [x x_X ->] _ n_x; apply/bigcupP.
  by exists x; rewrite // e2.
Qed.

Lemma fset_names_minsupp X : minsupp X (fset_names X).
Proof.
apply: minsupp_eqv; last first.
move=> /= s s_X; rewrite -[in RHS](imfset_id X).
apply/eq_in_imfset=> x x_in.
suff s_x: finsupp s `#` names x by rewrite supp_names.
move: s_X; apply: fdisjointSr; exact: bigcup_sup.
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (FSet.fset_type T) fset_names_minsupp.

#[hnf]
HB.instance Definition _ := DecNominal.copy {fset T} (FSet.fset_type T).

Lemma namesfsE X : names X = \bigcup_(x <- X) names x.
Proof. by []. Qed.

Lemma namesfsP n X : reflect (exists2 x, x \in X & n \in names x)
                             (n \in names X).
Proof.
rewrite namesfsE big_tnth; apply/(iffP (bigcup_finP _ _ _)).
  by move=> [i _ Pi]; eexists; eauto; apply/mem_tnth.
by case=> [x /seq_tnthP [/= i ->]]; eexists; eauto.
Qed.

Lemma namesfsPn n X : reflect (forall x, x \in X -> n \notin names x)
                              (n \notin names X).
Proof.
apply/(iffP idP).
  by move=> Pn x Px; apply: contra Pn=> Pn; apply/namesfsP; eauto.
by move=> P; apply/namesfsP=> - [x /P/negbTE ->].
Qed.

Lemma namesfsU X Y : names (X `|` Y) = names X `|` names Y.
Proof. by rewrite namesfsE bigcup_fsetU. Qed.

Lemma namesfs_subset X Y :
  fsubset X Y ->
  fsubset (names X) (names Y).
Proof. by move=> /eqP <-; rewrite namesfsU /fsubset fsetUA fsetUid. Qed.

Lemma namesfs0 : names fset0 = fset0.
Proof. by rewrite namesfsE big_nil. Qed.

Lemma names_fset (xs : seq T) : names (fset xs) = names xs.
Proof.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP.
  move=> n /namesfsP [x]; rewrite in_fset => x_xs n_x.
  by apply/namessP; eauto.
move=> n /namessP [x x_xs n_x].
by apply/namesfsP; exists x; rewrite ?in_fset.
Qed.

End FSetDecNominalOrdType.

Lemma namesfsnE (A : {fset name}) : names A = A.
Proof.
apply/eq_fset=> n; apply/namesfsP=> /=; have [inA|ninA] := boolP (n \in A).
  by exists n=> //; apply/namesnP.
by case=> [n' inA /namesnP nn']; move: ninA; rewrite nn' inA.
Qed.

Section FSetName.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types (s : {fperm name}) (n : name) (A N : {fset name}).

Lemma mem_renamefs s A n : (n \in rename s A) = (s^-1 n \in A).
Proof. by rewrite renamefsE (mem_imfset_can _ _ (renameK s) (renameKV s)). Qed.

Lemma mem_renamefsE s A n : (s n \in rename s A) = (n \in A).
Proof. by rewrite mem_renamefs fpermK. Qed.

Lemma rename_fdisjoint s A : finsupp s `#` A -> rename s A = A.
Proof. by move=> dis; apply: renameJ; rewrite namesfsnE. Qed.

Lemma finsupp_fix s N n : finsupp s `#` N -> n \in N -> s n = n.
Proof.
move=> dis nN; apply/finsuppPn/negP => /(fdisjointP dis).
by rewrite nN.
Qed.

Lemma fresh_for_fsetn n A : fresh_for n A <-> n \notin A.
Proof.
split=> [/fresh_forP|nA]; first by rewrite namesfsnE.
by apply/fresh_forP; rewrite namesfsnE.
Qed.

End FSetName.

Section FSetTrivialNominalOrdType.

Variable T : trivialNominalOrdType.

Let trivial_rename s (xs : {fset T}) : rename s xs = xs.
Proof.
by rewrite -[RHS]imfset_id renamefsE; apply/eq_imfset=> x; rewrite renameT.
Qed.

#[hnf]
HB.instance Definition _ :=
  DecNominal_isTrivial.Build (FSet.fset_type T) trivial_rename.
#[hnf]
HB.instance Definition _ :=
  TrivialNominal.copy {fset T} (FSet.fset_type T).

End FSetTrivialNominalOrdType.
