From HB Require Import structures.
From mathcomp Require Import boot.
From extructures Require Import ord fset fmap ffun fperm.
From nominal Require Import axioms name structures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section PreRenamingTheory.

Variable T : preRenamingType.

Implicit Types (s : {fperm name}) (x y z : T) (N : {fset name}).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition supp_lb2 x N :=
  forall n n', n \in N -> rename (fperm2 n n') x = x -> n' \in N.

Lemma supp_lb2_minsupp x N :
  supp x N ->
  supp_lb2 x N ->
  minsupp x N.
Proof.
move=> x_N Nmin; split => // N' x_N'; apply/fsubsetP=> n n_N.
move: (fresh _) (freshP (N `|` N')) => n'.
rewrite in_fsetU negb_or; case/andP => n'_N n'_N'.
have [//|n_N'] := boolP (n \in N').
rewrite (Nmin _ _ n_N) // x_N' // in n'_N *.
apply: (fdisjointSl (fsubset_finsupp_fperm2 n n')).
by rewrite !fdisjointUl fdisjoint0s !fdisjoint1s n_N' n'_N'.
Qed.

Lemma suppS x N1 N2 : N1 `<=` N2 -> supp x N1 -> supp x N2.
Proof.
move=> N1_sub_N2 x_N1 s s_N1; apply: x_N1; exact: fdisjointSr s_N1.
Qed.

End PreRenamingTheory.

Section RenamingTheory.

Variable T : renamingType.
Implicit Types (x y z : T) (s : {fperm name}) (N : {fset name}).
Implicit Types (n : name).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition supp2 x N :=
  forall n n',
    n \notin N -> n' \notin N -> rename (fperm2 n n') x = x.

Lemma supp2_supp x N : supp2 x N -> supp x N.
move=> fs s.
elim/fperm2_rect: s=> [_|n n' s Pn Pn' IH].
  by rewrite -(fperm2xx (fresh N)) fs // freshP.
have [->|neq dis] := altP (n =P n'); first by rewrite fperm2xx fperm_mul1s.
have n_nin: n \notin N.
  move/fdisjointP: dis; apply; rewrite mem_finsupp fpermM /= (finsuppPn Pn).
  by rewrite fperm2L eq_sym.
have n'_nin := (fdisjointP dis _ Pn').
have {dis} /IH dis: fdisjoint (finsupp s) N.
  apply/fdisjointP=> n'' Pn''; move/fdisjointP: dis; apply.
  rewrite mem_finsupp fpermM /=; case: fperm2P; last by rewrite -mem_finsupp.
    by rewrite -fperm_finsupp in Pn''; move=> e; rewrite e (negbTE Pn) in Pn''.
  by move=> _; apply: contra Pn=> /eqP ->.
by rewrite -renameA dis fs.
Qed.

Class HasFinSupp x :=
  has_suppP : exists N, supp x N.

Class Equivariant x :=
  equivariantP : supp x fset0.

Lemma eqvarI x :
  (forall s, rename s x = x) ->
  Equivariant x.
Proof. move=> e s _; exact: e. Qed.

Lemma rename0 s x : Equivariant x -> rename s x = x.
Proof. by apply; rewrite fdisjoints0. Qed.

Lemma eqvar_supp x N : Equivariant x -> supp x N.
Proof. exact/suppS/fsub0set. Qed.

Lemma eq_in_rename N s1 s2 x :
  supp x N ->
  {in N, s1 =1 s2} ->
  rename s1 x = rename s2 x.
Proof.
move=> x_N e; apply: (canRL (renameKV s2)); rewrite renameA.
apply/x_N/fdisjointP=> n; rewrite mem_finsupp fpermM /=.
by rewrite (can2_eq (fpermKV s2) (fpermK _)); apply/contra=> /e ->.
Qed.

Lemma supp_rename x N s :
  supp x N -> supp (rename s x) (s @` N).
Proof.
move=> x_N s' dis; rewrite renameA.
apply: (eq_in_rename x_N) => n n_N; rewrite fpermM /=.
have {}n_N : s n \in s @` N by apply/imfsetP; eauto.
by apply/finsuppPn; apply: contraTN n_N => ?; rewrite (fdisjointP dis).
Qed.

Lemma supp_lb_supp_lb2 x N :
  supp x N ->
  supp_lb x N ->
  supp_lb2 x N.
Proof.
move=> fs ms n n' n_N fix_x.
have [//|n'_N] := boolP (n' \in N).
have fs' := @supp_rename _ _ (fperm2 n n') fs; rewrite fix_x in fs'.
have n_N': n \notin fperm2 n n' @` N.
  rewrite -{1}(fperm2R n n') mem_imfset_inj //; exact: fperm_inj.
have /fsubsetP/(_ _ n_N) := ms _ fs'; by rewrite (negbTE n_N').
Qed.

Lemma minsuppP x N : minsupp x N ->
  forall N', reflect (supp x N') (N `<=` N').
Proof.
move=> [x_N minN] N'; apply/(iffP idP); last exact: minN.
move=> N_N'; exact: suppS x_N.
Qed.

Lemma minsupp_eq x N1 N2 : minsupp x N1 -> minsupp x N2 -> N1 = N2.
Proof.
move=> minN1 minN2; apply/eqP; rewrite eqEfsubset; apply/andP; split.
- by apply/(minsuppP minN1); case: minN2.
- by apply/(minsuppP minN2); case: minN1.
Qed.

Lemma supp_supp2 x N : supp x N -> supp2 x N.
Proof.
move=> fs n n' n_N n'_N; rewrite fs //.
apply: (fdisjointSl (fsubset_finsupp_fperm2 _ _)).
by rewrite !fdisjointUl fdisjoint0s !fdisjoint1s n_N n'_N.
Qed.

Lemma renameP N s x : supp x N -> rename s x = rename (fperm s N) x.
Proof.
move=> /eq_in_rename; apply=> n n_in; symmetry; apply/fpermE=> // n1 n2 _ _.
exact: fperm_inj.
Qed.

Lemma suppI x N1 N2 :
  supp x N1 -> supp x N2 -> supp x (N1 `&` N2).
Proof.
move=> /supp_supp2 fs1 /supp_supp2 fs2.
apply: supp2_supp => n1 n2.
have [->|n1n2] := altP (n1 =P n2); first by rewrite fperm2xx rename1.
rewrite !in_fsetI; case/nandP=> n1_nin; case/nandP=> n2_nin.
- exact: fs1 n1_nin n2_nin.
- move: (fresh _) (freshP (n1 |` (n2 |` (N1 `|` N2)))) => n3.
  rewrite !in_fset1U !in_fsetU !negb_or.
  case/and4P => n3n1 n3n2 n3N1 n3N2.
  rewrite -(@fperm2D _ n2 n3 n1) // 1?eq_sym //.
  rewrite -{2}(fperm2R n2 n3) -fperm2J fperm2V -!renameA fs2 //.
  by rewrite fs1 // fs2.
- move: (fresh _) (freshP (n1 |` (n2 |` (N1 `|` N2)))) => n3.
  rewrite !in_fset1U !in_fsetU !negb_or.
  case/and4P => n3n1 n3n2 n3N1 n3N2.
  rewrite -(@fperm2D _ n2 n3 n1) // 1?eq_sym //.
  rewrite -{2}(fperm2R n2 n3) -fperm2J fperm2V -!renameA fs1 //.
  by rewrite fs2 // fs1.
- exact: fs2 n1_nin n2_nin.
Qed.

End RenamingTheory.

(** Instance search for [Equivariant x] and [HasFinSupp x] waits until the
    head of [x] is known.  Otherwise, a lemma with an implicit equivariance
    or support argument for a function that is not yet inferred (e.g.
    [bindE] used as a view) triggers a search on [Equivariant ?f], which can
    guess a wrong function or diverge (e.g. through [app_eqvar]). *)

#[export] Hint Mode Equivariant - ! : typeclass_instances.
#[export] Hint Mode HasFinSupp - ! : typeclass_instances.

Section DecNominalTheory.

Variable T : decNominalType.

Implicit Types (s : {fperm name}) (x : T) (n : name).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Lemma supp_names x : supp x (names x).
Proof. by case: (namesP x). Qed.

Lemma supp2_names x : supp2 x (names x).
Proof. apply: supp_supp2; exact: supp_names. Qed.

Lemma supp_lb_names x : supp_lb x (names x).
Proof. by case: (namesP x). Qed.

Lemma supp_lb2_names x : supp_lb2 x (names x).
Proof.
apply: supp_lb_supp_lb2; [exact: supp_names|exact: supp_lb_names].
Qed.

(* TODO: Rename this *)

Lemma mem_names' n x :
  reflect (forall n', rename (fperm2 n n') x = x -> n' \in names x)
          (n \in names x).
Proof.
apply/(iffP idP); first by move=> n_in n'; apply: supp_lb2_names.
by apply; rewrite fperm2xx rename1.
Qed.

(* TODO: Mark as deprecated *)
Lemma renameJ s x : finsupp s `#` names x -> rename s x = x.
Proof. exact: supp_names. Qed.

(* TODO: Rename to names_eq0P *)
Lemma names0P x : reflect (forall s, rename s x = x) (names x == fset0).
Proof.
apply/(iffP eqP).
  by move=> eq0 s; rewrite renameJ // eq0 fdisjoint_sym fdisjoint0s.
move=> reE; apply/eqP; rewrite eqEfsubset fsub0set andbT.
apply/fsubsetP=> n inN; move: (reE (fperm2 n (fresh (names x)))).
by move/(supp_lb2_names inN); apply/contraTT; rewrite freshP.
Qed.

Lemma eq_in_renameN s1 s2 x :
  {in names x, s1 =1 s2} ->
  rename s1 x = rename s2 x.
Proof. apply: eq_in_rename; exact: supp_names. Qed.

Lemma renamePN s x : rename s x = rename (fperm s (names x)) x.
Proof. apply: renameP; exact: supp_names. Qed.

Lemma names_fsubsetP x N : reflect (supp x N) (names x `<=` N).
Proof. exact: (minsuppP (namesP x)). Qed.

Lemma names0 x : Equivariant x -> names x = fset0.
Proof. by move=> eqv_x; apply/eqP/names0P=> s; rewrite rename0. Qed.

Lemma eq_names x N : minsupp x N -> names x = N.
Proof. apply/minsupp_eq/namesP. Qed.

End DecNominalTheory.

Section DecNominalOrdTheory.

Variable T : decNominalOrdType.

Implicit Types (s : {fperm name}) (x : T) (n : name).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Lemma mem_names n x (X : {fset name}) :
  (forall n', n' \notin X -> rename (fperm2 n n') x != x) ->
  n \in names x.
Proof.
move/(_ (fresh (names x `|` X)))=> h; move: (freshP (names x `|` X)).
rewrite in_fsetU negb_or=> /andP [P /h {h}].
by apply: contraNT=> Pn; apply/eqP; rewrite supp2_names.
Qed.

End DecNominalOrdTheory.

Lemma namesT (T : trivialNominalType) (x : T) : names x = fset0.
Proof. apply/eqP/names0P=> s; exact: renameT. Qed.
