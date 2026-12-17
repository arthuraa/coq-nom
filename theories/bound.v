From Stdlib Require Import RelationClasses.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures quotient.
From nominal.instances Require Import trivial name function fsfun mem fset.
From nominal.support Require Import basic function infer fresh.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Values with bound names

    Given an equivariant function [l : T -> {fset name}] that selects the
    bound names of a value, [bound l] is the quotient of [T] by renaming
    of the bound names ([bound_rel], [bindE]).  It is defined for any
    [nominalType] [T], as a record wrapping a quotient, so that it does not
    unfold to the quotient.  The relation does not mention the names of
    its arguments, which are not computable in general; instead, it refers
    to a support [N]: [x] and [y] are related when some permutation [s]
    maps [x] to [y] and fixes [N `\` l x].  Even so, the names fresh for
    [bind x] are exactly the bound names of [x] and the names fresh for [x]
    ([fresh_for_bind]).

    When [T] is a [decNominalOrdType], [bound l] is a decidable, ordered
    nominal type: [unbind] picks a representative whose bound names avoid
    a given set ([unbindK], [unbindP]), the names of [bind x] are the free
    names of [x] ([namesbE]), [elimb] eliminates bound values, and its
    order comes from canonical representatives of the classes
    ([bound_reprK]). *)

(** ** The binding relation *)

Section BoundRel.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Implicit Types (x y z : T) (s : {fperm name}) (N : {fset name}).

Definition bound_rel (e : Equivariant l) x y :=
  exists s N, [/\ supp x N, finsupp s `#` N `\` l x & rename s x = y].

Local Abbreviation R := (bound_rel eq_l).

Lemma bound_rel_refl : Reflexive R.
Proof.
move=> x; have [N fsN] := nominalP x; exists 1, N; split=> //.
- by rewrite finsupp1 fdisjoint0s.
- by rewrite rename1.
Qed.

Lemma bound_rel_sym : Symmetric R.
Proof.
move=> x _ [s [N [fsN dis <-]]].
exists s^-1, (rename s N); split.
- rewrite renamefsE; exact: supp_rename.
- rewrite finsupp_inv -(rename_funEV eq_l) -rename_funEV2.
  by rewrite rename_fdisjoint.
- by rewrite renameK.
Qed.

Lemma bound_rel_trans : Transitive R.
Proof.
move=> x y z [s1 [N1 [fs1 dis1 e1]]] [s2 [N2 [fs2 dis2 e2]]].
exists (s2 * s1), (N1 `&` rename s1^-1 N2); split.
- apply: suppI fs1 _; rewrite -(renameK s1 x) e1 renamefsE.
  exact: supp_rename.
- apply/fdisjointP => n; rewrite mem_finsupp fpermM /= in_fsetD in_fsetI.
  rewrite mem_renamefs fperm_invK => h; apply/negP.
  case/andP => nl /andP [nN snN]; move: h.
  have sn : s1 n = n by apply: finsupp_fix dis1 _; rewrite in_fsetD nl.
  have nl' : n \notin l y.
    by rewrite -e1 -(rename_funEV eq_l) -[X in X \in _]sn mem_renamefsE.
  rewrite sn (finsupp_fix dis2) ?eqxx // in_fsetD nl' /=.
  by rewrite -[X in X \in _]sn.
- by rewrite -renameA e1.
Qed.

Lemma bound_rel_rename r x y : R x y -> R (rename r x) (rename r y).
Proof.
case=> s [N [fsN dis e]].
exists (r * s * r^-1), (rename r N); split.
- rewrite renamefsE; exact: supp_rename.
- rewrite finsuppJ -(rename_funEV eq_l) -rename_funEV2.
  apply/fdisjointP => _ /imfsetP [n ns ->].
  rewrite mem_renamefsE; exact: (fdisjointP dis).
- rewrite -e renameA -fperm_mulA fperm_mulVs fperm_muls1.
  by rewrite renameA.
Qed.

#[export] Instance bound_rel_equiv : Equivalence R.
Proof.
by split; [exact: bound_rel_refl|exact: bound_rel_sym|exact: bound_rel_trans].
Qed.

#[export] Instance bound_rel_eqvar : Equivariant R.
Proof. exact/eqvar_relI/bound_rel_rename. Qed.

(** [bound l] wraps the quotient in a record, so that it does not unfold to
    [quot]. *)

Record bound := Bound { bound_quot : quot R }.

End BoundRel.

Arguments bound_rel {T} l e x y.
Arguments bound {T} l {eq_l}.
Arguments Bound {T l eq_l} bound_quot.
Arguments bound_quot {T l eq_l} b.

Canonical bound_eqv (T : nominalType) (l : T -> {fset name})
  (eq_l : Equivariant l) := EqvarEquiv (bound_rel l eq_l).

HB.lock Definition bound_rename (T : nominalType) (l : T -> {fset name})
    (eq_l : Equivariant l) (s : {fperm name}) (bx : bound l) : bound l :=
  Bound (rename s (bound_quot bx)).

Section BoundNominal.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Local Abbreviation bound := (@bound T l eq_l).
Local Abbreviation bound_rename := (@bound_rename T l eq_l).

HB.instance Definition _ := hasRenaming.Build bound bound_rename.

Lemma rename_Bound s q : rename s (Bound q : bound) = Bound (rename s q).
Proof. by rewrite /rename /= bound_rename.unlock. Qed.

Lemma bound_rename1 : ren_left_id bound.
Proof. by case=> q; rewrite rename_Bound rename1. Qed.

Lemma bound_renameA : ren_associative bound.
Proof. by move=> s1 s2 [q]; rewrite !rename_Bound renameA. Qed.

HB.instance Definition _ :=
  isRenaming.Build bound bound_rename1 bound_renameA.

Lemma bound_nominalP (bx : bound) : exists N, supp bx N.
Proof.
case: bx => q; have [N fs_q] := nominalP q; exists N => s dis.
by rewrite rename_Bound fs_q.
Qed.

HB.instance Definition _ := Renaming_isNominal.Build bound bound_nominalP.

End BoundNominal.

HB.lock Definition bind {T : nominalType} {l : T -> {fset name}}
    {eq_l : Equivariant l} (x : T) : bound l :=
  Bound (Quot x).

Section BindNominal.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Local Abbreviation bound := (@bound T l eq_l).
Local Abbreviation bind := (@bind T l eq_l).

Implicit Types (x : T) (bx : bound).

Lemma bindE x1 x2 : bind x1 = bind x2 <-> bound_rel l eq_l x1 x2.
Proof.
rewrite bind.unlock; have := @QuotE _ (bound_rel l eq_l) _ x1 x2.
by case=> e1 e2; split=> [/(f_equal bound_quot)/e1|/e2 ->].
Qed.

Lemma bound_ind (P : bound -> Prop) :
  (forall x, P (bind x)) -> forall bx, P bx.
Proof.
move=> Pb [q]; elim/(@quot_ind _ (bound_rel l eq_l)): q => x.
by move: (Pb x); rewrite bind.unlock.
Qed.

Lemma rename_bind s x : rename s (bind x) = bind (rename s x).
Proof. by rewrite bind.unlock rename_Bound rename_Quot. Qed.

#[global] Instance bind_eqvar : Equivariant bind.
Proof. by apply/eqvarIf => s x; rewrite rename_bind. Qed.

(** The bound names of [x] are fresh for [bind x], and so are the names fresh
    for [x]; there are no others. *)

Lemma supp_bind x N : supp x N -> supp (bind x) (N `\` l x).
Proof.
by move=> fsx s dis; rewrite rename_bind; apply/esym/bindE; exists s, N.
Qed.

Lemma fresh_for_bind a x :
  fresh_for a (bind x) <-> a \in l x \/ fresh_for a x.
Proof.
split=> [[N fsN aN]|]; last first.
  case=> [al|[N fsx aN]].
    have [N fsx] := nominalP x; exists (N `\` l x); first exact: supp_bind.
    by rewrite in_fsetD al.
  exists (N `\` l x); first exact: supp_bind.
  by rewrite in_fsetD (negbTE aN) andbF.
have [al|al] := boolP (a \in l x); [by left|right].
have [Nx fsx] := nominalP x; move: (fresh _) (freshP (N `|` Nx)) => b.
rewrite in_fsetU negb_or => /andP [bN bNx].
have e : bind x = bind (rename (fperm2 a b) x).
  by rewrite -rename_bind fresh_for_swap //; exists N.
case/bindE: e => s [N1 [fsN1 dis1 e1]].
have ay : fresh_for a (rename (fperm2 a b) x).
  rewrite -[a in fresh_for a _](fperm2R a b).
  by apply/fresh_for_rename; exists Nx.
have [aN1|aN1] := boolP (a \in N1); last by exists N1.
have sa : s a = a by apply: (finsupp_fix dis1); rewrite in_fsetD al.
by move: ay; rewrite -e1 -[a in fresh_for a _]sa => /fresh_for_rename.
Qed.

End BindNominal.

(** ** Decidable bound values *)

Module BoundEq.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Section Def.

Variable T : decNominalOrdType.
Variable l : T -> {fset name}.

Implicit Types (x y : T) (s : {fperm name}).

Definition eq x y :=
  has (fun s => [&& finsupp s `#` names x `\` l x & rename s x == y])
      (fperm_on (names x `|` names y)).

Lemma eqP x y :
  reflect (exists2 s : {fperm name}, finsupp s `#` names x `\` l x &
                      rename s x = y)
          (eq x y).
Proof.
apply/(iffP idP); first by case/hasP=> s s_in /andP [dis /eqP e]; eauto.
case=> s dis e; rewrite /eq /=; apply/hasP.
have inj: {in names x &, injective s} by move=> ????; apply: fperm_inj.
exists (fperm s (names x)).
  by rewrite -in_fperm_on -e -[names (rename _ _)]rename_funEV finsupp_fperm.
apply/andP; split.
  move: dis; rewrite 2![_ `#` _ `\` _]fdisjoint_sym.
  move=> /fdisjointP dis; apply/fdisjointP=> n n_in.
  move: (dis _ n_in); rewrite 2!mem_finsuppN=> /eqP {2}<-; apply/eqP.
  by apply/fpermE=> //; case/fsetDP: n_in.
rewrite -e; apply/eqP.
apply: (eq_in_rename (@supp_names _ x))=> n n_in; exact/fpermE.
Qed.

End Def.

End BoundEq.

Section DecBound.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Local Abbreviation bound := (@bound T l eq_l).
Local Abbreviation bind := (@bind T l eq_l).

Implicit Types (x : T) (bx : bound).

Lemma bound_relP x1 x2 :
  bound_rel l eq_l x1 x2 <->
  exists2 s : {fperm name}, finsupp s `#` names x1 `\` l x1 &
                           rename s x1 = x2.
Proof.
split.
- case=> s [N [fsN dis e]]; exists s => //.
  apply: fdisjointSr dis; apply: fsetSD; exact/names_fsubsetP.
- case=> s dis e; exists s, (names x1); split=> //; exact: supp_names.
Qed.

Lemma bind_eqP x1 x2 :
  (exists2 s : {fperm name},
      finsupp s `#` names x1 `\` l x1 &
        rename s x1 = x2) <->
    bind x1 = bind x2.
Proof. by rewrite bindE bound_relP. Qed.

Definition bound_eqb x y := BoundEq.eq l x y.

Lemma bound_eqbP x y : reflect (bound_rel l eq_l x y) (bound_eqb x y).
Proof. by apply: (iffP (BoundEq.eqP _ _ _)) => /bound_relP. Qed.

End DecBound.

HB.lock Definition bound_repr (T : decNominalOrdType) (l : T -> {fset name})
    (eq_l : Equivariant l) (bx : bound l) : T :=
  qrepr (@bound_eqbP T l eq_l) (bound_quot bx).

Section DecBoundOrd.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Local Abbreviation bound := (@bound T l eq_l).
Local Abbreviation bind := (@bind T l eq_l).
Local Abbreviation bound_repr := (@bound_repr T l eq_l).

Lemma bound_reprK : cancel bound_repr bind.
Proof.
case=> q; rewrite bound_repr.unlock bind.unlock; congr Bound.
exact: (qreprK (@bound_eqbP T l eq_l) q).
Qed.

HB.instance Definition _ := Equality.copy bound (can_type bound_reprK).
HB.instance Definition _ := Choice.copy bound (can_type bound_reprK).
HB.instance Definition _ : hasOrd bound := CanHasOrd bound_reprK.

End DecBoundOrd.

HB.lock Definition unbind (T : decNominalOrdType) (l : T -> {fset name})
    (eq_l : Equivariant l) (D : {fset name}) (bx : bound l) : T :=
  let x := bound_repr bx in
  rename (avoid (D `\` (names x `\` l x))%fset (names x)) x.

Section Bound.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Local Abbreviation bound := (@bound T l eq_l).
Local Abbreviation bind := (@bind T l eq_l).
Local Abbreviation unbind := (@unbind T l eq_l).

Implicit Types (D : {fset name}) (x : T).
Implicit Types (bx : bound).

Lemma unbindK D : cancel (unbind D) bind.
Proof.
move=> bx; rewrite unbind.unlock /=.
rewrite -[RHS](bound_reprK bx); move: (bound_repr bx) => {bx} x.
apply/esym/bind_eqP; eexists; last by eauto.
move: (supp_avoid (D `\` (names x `\` l x)) (names x)).
apply: fdisjointSr; apply/fsubsetP=> n /fsetDP [n_in n_nin].
by rewrite !(in_fsetD, negb_and, negb_or, negbK) /= n_in n_nin.
Qed.

Lemma unbindP D bx : D `#` l (unbind D bx).
Proof.
rewrite unbind.unlock /=.
move: (bound_repr bx) => {bx} x.
set s := avoid (D `\` (names x `\` l x)) (names x); set x' := rename _ _.
rewrite -(fsetID D (names x `\` l x)) fdisjointUl; apply/andP; split.
  apply: (fdisjointSl (fsubsetIr _ _)).
  suff ->: names x `\` l x = names x' `\` l x'.
    rewrite fdisjoint_sym; apply/fdisjointP=> n n_in.
    by rewrite in_fsetD negb_and negbK n_in.
  symmetry.
  rewrite /x' -rename_funEV -[l _]rename_funEV -rename_funEV2.
  rewrite renameJ // namesfsnE.
  move: (supp_avoid (D `\` (names x `\` l x)) (names x)).
  apply: fdisjointSr; apply/fsubsetP=> n /fsetDP [n_in n_nin].
  by rewrite !(in_fsetD, negb_and, negb_or, negbK) /= n_in n_nin.
rewrite fdisjoint_sym /x' -[l x']namesfsnE.
apply: (@fdisjointSl _ _ (names x')).
- exact/names_fsubsetP/app_supp_eqv/supp_names.
- rewrite /x' -rename_funEV /s; exact: avoidP.
Qed.

(* FIXME: Find better name for this *)
Lemma bind_eqPs x1 x2 :
  (exists s : {fperm name},
      [/\ finsupp s `#` names x1 `\` l x1,
          finsupp s `<=` l x1 `|` l x2 &
          rename s x1 = x2]) <->
    bind x1 = bind x2.
Proof.
split.
  by move=> [s [dis sub e]]; apply/bind_eqP; eauto.
move=> /bind_eqP [s dis <- {x2}].
(* FIXME: This might be useful somewhere else *)
have sub : finsupp (fperm s (names x1)) `<=` finsupp s.
  apply/fsubsetP=> /= n n_in.
  case/fsubsetP/(_ _ n_in)/fsetUP: (finsupp_fperm s (names x1))=> [n_in_x1|].
    by move: n_in; rewrite !mem_finsupp fpermE // => ????; apply: fperm_inj.
  case/imfsetP => n' n'_in e_n'; move: n_in; rewrite e_n'.
  rewrite fperm_finsupp.
  have -> : s n' = fperm s (names x1) n'.
    by rewrite fpermE // => ????; apply: fperm_inj.
  rewrite fperm_finsupp mem_finsupp fpermE ?mem_finsupp // => ????.
  exact: fperm_inj.
exists (fperm s (names x1)).
split; last by rewrite -renameP //; exact: supp_names.
  by apply: fdisjointSl; eauto.
apply/fsubsetP=> n n_in.
case/fsubsetP/(_ _ n_in)/fsetUP: (finsupp_fperm s (names x1)) => n_in_x.
  move/fsubsetP/(_ _ n_in) in sub; move/fdisjointP/(_ _ sub): dis.
  by rewrite in_fsetD negb_and negbK n_in_x orbF in_fsetU => ->.
case/imfsetP: n_in_x n_in => {} n n_in -> sn_in.
move/fsubsetP/(_ _ sn_in): sub; rewrite fperm_finsupp => n_in_s.
apply/fsetUP; right; rewrite -[l _]rename_funEV -renamenE.
rewrite -[mem _]rename_funEV -rename_funEV2 renameT.
move/fdisjointP/(_ _ n_in_s): dis.
by rewrite in_fsetD negb_and negbK n_in orbF.
Qed.

CoInductive ubind_spec D x : T -> Prop :=
| UBindSpec (s : {fperm name}) of finsupp s `#` names x `\` l x
  & finsupp s `#` D : ubind_spec D x (rename s x).

Lemma ubindP D x : D `#` l x -> ubind_spec D x (unbind D (bind x)).
Proof.
case/esym/bind_eqP: (unbindK D (bind x)) (unbindP D (bind x))=> s dis <- disx.
pose s' := fperm s (l x).
have dis': finsupp s' `#` names x `\` l x.
  apply: (fdisjointSl (finsupp_fperm s (l x))).
  rewrite fdisjoint_sym; apply/fdisjointP=> n /fsetDP [] n_in n_nin.
  rewrite in_fsetU negb_or n_nin /=.
  have e : s n = n.
    apply/finsuppPn; move: dis; rewrite fdisjoint_sym; move/fdisjointP; apply.
    by apply/fsetDP; split.
  rewrite -e mem_imfset_inj //; exact: fperm_inj.
have e: rename s x = rename s' x.
  apply/(eq_in_rename (@supp_names _ x))=> n n_in; symmetry; rewrite /s'.
  have [n_in'|n_nin] := boolP (n \in l x).
    rewrite fpermE // => ????; exact: fperm_inj.
  by transitivity n; last symmetry; apply/finsuppPn; [move: dis'|move: dis];
  rewrite fdisjoint_sym; move/fdisjointP; apply; apply/fsetDP; split.
move=> dis''; rewrite e; apply: UBindSpec=> //; rewrite fdisjoint_sym.
apply: (fdisjointSr (finsupp_fperm _ _)).
by rewrite fdisjointUr dis'' /= -renamefsE rename_funEV.
Qed.

Lemma ubindP0 x : ubind_spec fset0 x (unbind fset0 (bind x)).
Proof. exact: ubindP (fdisjoint0s _). Qed.

End Bound.

Arguments ubindP {_ _ _ _ _} _.

HB.lock Definition bound_names (T : decNominalOrdType) (l : T -> {fset name})
    (eq_l : Equivariant l) (bx : bound l) : {fset name} :=
  let x := unbind fset0 bx in
  (names x `\` l x)%fset.

Section Bound.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Local Abbreviation bound := (@bound T l eq_l).
Local Abbreviation bind := (@bind T l eq_l).
Local Abbreviation unbind := (@unbind T l eq_l).
Local Abbreviation bound_names := (@bound_names T l eq_l).

Implicit Types (D : {fset name}) (x : T).
Implicit Types (bx : bound).

Let bound_rename_morph s x : rename s (bind x) = bind (rename s x).
Proof. exact: rename_bind. Qed.

Let bound_names_morph x : bound_names (bind x) = names x `\` l x.
Proof.
rewrite bound_names.unlock /=; case: ubindP0=> s' dis _.
rewrite -[l _]rename_funEV -[names _]rename_funEV -rename_funEV2.
by rewrite renameJ // namesfsnE.
Qed.

Lemma bound_namesP bx : minsupp bx (bound_names bx).
Proof.
apply: supp_lb2_minsupp.
- move=> s.
  rewrite -[bx](unbindK fset0) bound_names_morph; move: (unbind _ _)=> {bx} x.
  rewrite bound_rename_morph => dis; apply/esym/bind_eqP; eexists=> //.
  exact: dis.
- move=> /= n n'.
  rewrite -[bx](unbindK fset0) bound_names_morph; set s := fperm2 n n'.
  move/(mem_imfset (rename s)); rewrite -[rename s @` _]renamefsE.
  move: {bx} (unbind _ _)=> x; rewrite bound_rename_morph {1}/s renamenE.
  rewrite fperm2L => n'_in e; rewrite -bound_names_morph -e bound_names_morph.
  by rewrite -rename_funEV -[l _]rename_funEV -rename_funEV2.
Qed.

HB.instance Definition _ := Nominal_isDecNominal.Build bound bound_namesP.

Lemma namesbE x : names (bind x) = names x `\` l x.
Proof. exact: bound_names_morph. Qed.

Section Elim.

Variable S : decNominalType.
Variable f : T -[fs]-> S.
Hypothesis f_binds :
  forall N x, supp f N -> N `#` l x -> names (f x) `#` l x.
Implicit Types y : S.

Lemma elimb_def bx :
  {y | forall x N, supp f N -> N `#` l x -> bx = bind x -> y = f x}.
Proof.
apply: uchoose; have [N1 fsN1] := nominalP f.
move: (unbind _ _) (unbindK N1 bx) (unbindP N1 bx) => x1 e1 x1P.
exists (f x1); split; last by move=> y yP; have <- // := yP x1 N1 fsN1.
move=> x2 N2 fsN2 x2P; rewrite -{}e1 => e.
have {}x1P: N1 `&` N2 `#` l x1 by apply: fdisjointSl x1P; exact: fsubsetIl.
have {}x2P: N1 `&` N2 `#` l x2 by apply: fdisjointSl x2P; exact: fsubsetIr.
have fsN := suppI fsN1 fsN2.
move: (_ `&` _) => {N1 N2 fsN1 fsN2} /= N in x1P x2P fsN *.
case/bind_eqPs: e => {bx} [s [s_x1 s_sub x1x2]].
have xP : N `#` l x1 `|` l x2 by rewrite fdisjointUr x1P.
have s_N: finsupp s `#` N by rewrite fdisjoint_sym; exact: fdisjointSr xP.
rewrite -x1x2 -[in RHS](fsN _ s_N) rename_fsfunE.
suff e : supp (f x1) (N `|` names x1 `\` l x1).
  by rewrite e // fdisjointUr s_N.
have fs_f: supp (fsfun_val f) (N `|` names x1).
  rewrite supp_eqv_inj; first exact: fsfun_val_inj.
  by apply: suppS fsN; rewrite fsubsetUl.
have fs_x1: supp x1 (N `|` names x1).
  by apply: suppS (@supp_names _ x1); rewrite fsubsetUr.
have names_ub: names (f x1) `<=` N `|` names x1.
  exact/names_fsubsetP/app_supp.
apply/names_fsubsetP; have -> : N = N `\` l x1 by exact/esym/fsetDidPl.
have <- : names (f x1) `\` l x1 = names (f x1).
  by apply/fsetDidPl/f_binds; eauto.
by rewrite -fsetDUl fsetSD.
Qed.

Definition elimb bx := sval (elimb_def bx).

Lemma elimbE x N :
  supp f N ->
  N `#` l x ->
  elimb (bind x) = f x.
Proof.
rewrite /elimb; case: elimb_def => /= y yP fs_f N_x.
exact: yP fs_f N_x _.
Qed.

End Elim.

End Bound.

Section TrivialNominalType.

Variable T : trivialNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Let bound_renameT s (bx : bound l) : rename s bx = bx.
Proof.
rewrite -(unbindK fset0 bx) -rename_funE [rename s bind]rename0.
by rewrite renameT.
Qed.

HB.instance Definition _ :=
  DecNominal_isTrivial.Build (bound l) bound_renameT.

End TrivialNominalType.
