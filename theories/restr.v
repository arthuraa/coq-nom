From Stdlib Require Import Ascii String RelationClasses.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures quotient bound.
From nominal.instances Require Import trivial name function prod option fsfun mem.
From nominal.instances Require Import sub fset.
From nominal.support Require Import basic function infer fresh.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Name restriction

    This file defines restriction types ([restrType]), the free restriction
    type [restr T], elimination principles for it ([elimr], [mapr]), the
    freshness quantifier [new], and related operations ([expose], [oexpose],
    [pliftr2]).

    The free restriction type [restr T] is defined for any [nominalType] [T]
    as a record wrapping a quotient of [{fset name} * T] ([restr_rel],
    [Restr_eqE]), so that it does not unfold to the quotient.  The names
    fresh for [Restr A x] are those of [A] and those fresh for [x]
    ([fresh_for_Restr]).  When [T] is a
    [decNominalOrdType], [restr T] is a decidable, ordered restriction
    type: it embeds into [bound] ([to_bound]), which gives its names
    ([namesrE]) and eliminator ([elimr]), and its order comes from canonical
    representatives of the classes ([restr_reprK]). *)

HB.mixin Record DecNominal_isRestriction T of DecNominal T := {
  hide : {fset name} -> T -> T;
  hide_eqvar : Equivariant hide;
  hideI : forall (N : {fset name}) x,
      hide N x = hide (N `&` names x)%fset x;
  hideU : forall (N1 N2 : {fset name}) x,
      hide N1 (hide N2 x) = hide (N1 `|` N2)%fset x;
  hide0 : forall x, hide fset0 x = x;
  hideP : forall (N : {fset name}) x, (N `#` names (hide N x))%fset;
}.

#[short(type="restrType")]
HB.structure Definition Restriction :=
  {T of DecNominal T & DecNominal_isRestriction T}.

#[short(type="restrOrdType")]
HB.structure Definition RestrictionOrd :=
  {T of DecNominalOrd T & DecNominal_isRestriction T}.

Global Existing Instance hide_eqvar.

Section RestrictionTheory.

Variable T : restrType.

Local Open Scope fset_scope.

Implicit Types (A : {fset name}) (x : T) (n : T).

Lemma hideD A x : A `#` names x -> hide A x = x.
Proof. by rewrite hideI=> /eqP ->; rewrite hide0. Qed.

Lemma names_hide A x : names (hide A x) `<=` names x `\` A.
Proof.
apply/fsubsetP=> /= n n_in.
have n_nin: n \notin A by move: n_in; apply/contraTN/fdisjointP/hideP.
suff: names (hide A x) `<=` names A `|` names x.
  move/fsubsetP/(_ _ n_in).
  by rewrite in_fsetU in_fsetD namesfsnE (negbTE n_nin).
have ?: supp (@hide T) (names A `|` names x) by apply: eqvar_supp.
have ?: supp A (names A `|` names x).
  apply: suppS (fsubsetUl _ _) _; exact: supp_names.
have ?: supp x (names A `|` names x).
  apply: suppS (fsubsetUr _ _) _; exact: supp_names.
by apply/names_fsubsetP/app_supp2.
Qed.

Lemma fresh_for_hide (a : name) A x :
  a \in A \/ fresh_for a x -> fresh_for a (hide A x).
Proof.
move=> h; apply/fresh_forP/negP => /(fsubsetP (names_hide A x)).
rewrite in_fsetD => /andP [aA ax]; case: h => [aA'|/fresh_forP].
  by rewrite aA' in aA.
by rewrite ax.
Qed.

End RestrictionTheory.

#[short(type="trivialRestrType")]
HB.structure Definition TrivialRestriction :=
  {T of Restriction T & DecNominal_isTrivial T}.

#[short(type="trivialRestrOrdType")]
HB.structure Definition TrivialRestrictionOrd :=
  {T of RestrictionOrd T & DecNominal_isTrivial T}.

HB.factory Record TrivialNominal_isRestriction T of TrivialNominal T := {}.

HB.builders Context T & TrivialNominal_isRestriction T.

Open Scope fset_scope.
Open Scope fperm_scope.

Implicit Types (N : {fset name}) (x : T).

Definition thide N x := x.

Instance thide_eqvar : Equivariant thide.
Proof. solve_equivariant. Qed.

Lemma thideI N x : thide N x = thide (N `&` names x) x.
Proof. by []. Qed.

Lemma thideU N1 N2 x : thide N1 (thide N2 x) = thide (N1 `|` N2) x.
Proof. by []. Qed.

Lemma thide0 x : thide fset0 x = x.
Proof. by []. Qed.

Lemma thideP N x : N `#` names (thide N x).
Proof. by rewrite /thide namesT fdisjoints0. Qed.

HB.instance Definition _ :=
  DecNominal_isRestriction.Build
    T _ thideI thideU thide0 thideP.

HB.end.

Section TrivialRestrictionTheory.

Variables T : trivialRestrType.

Implicit Types (N : {fset name}) (x : T).

Lemma hideT N x : hide N x = x.
Proof. by rewrite hideI namesT fsetI0 hide0. Qed.

End TrivialRestrictionTheory.

(* No [#[hnf]] on these instances: it makes them slow (cf.
   [instances/trivial.v]). *)
HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build nat.
HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build bool.
HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build Prop.
HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build unit.
HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build void.
HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build comparison.
HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build ascii.
HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build string.

Section OptionRestriction.

Variable T : restrType.

Local Open Scope fset_scope.

Implicit Types (A : {fset name}) (ox : option T).

Definition option_hide A := @omap T _ (hide A).

#[local]
Instance option_hide_eqvar : Equivariant option_hide.
Proof. solve_equivariant. Qed.

Lemma option_hideI A ox :
  option_hide A ox = option_hide (A `&` names ox) ox.
Proof. by case: ox => [x|] //=; rewrite hideI. Qed.

Lemma option_hideU A1 A2 ox :
  option_hide A1 (option_hide A2 ox) = option_hide (A1 `|` A2) ox.
Proof. by case: ox => [x|] //=; rewrite hideU. Qed.

Lemma option_hide0 ox : option_hide fset0 ox = ox.
Proof. by case: ox => [x|] //=; rewrite hide0. Qed.

Lemma option_hideP N ox : N `#` names (option_hide N ox).
Proof. by case: ox => [x|] //=; rewrite ?hideP ?fdisjoints0. Qed.

HB.instance Definition _ :=
  DecNominal_isRestriction.Build
    (option T)
    _
    option_hideI option_hideU option_hide0 option_hideP.

End OptionRestriction.

HB.instance Definition _ (T : restrOrdType) :=
  Restriction.on (option T).

(** [exposed T] is a copy of [option T] with a different restriction
    structure: hiding names that occur in [x] collapses [Some x] to [None],
    while hiding fresh names leaves it unchanged.  It works for any
    [decNominalType], and is used as the target of [oexpose]. *)

Definition exposed (T : Type) := option T.

HB.instance Definition _ (T : decNominalType) := DecNominal.on (exposed T).
HB.instance Definition _ (T : decNominalOrdType) :=
  DecNominalOrd.on (exposed T).

Section ExposedRestriction.

Variable T : decNominalType.

Local Open Scope fset_scope.

Implicit Types (A : {fset name}) (ox : exposed T).

Definition exposed_hide A ox : exposed T :=
  if ox is Some x then if A `#` names x then Some x else None else None.

#[local]
Instance exposed_hide_eqvar : Equivariant exposed_hide.
Proof. rewrite /exposed_hide; solve_equivariant. Qed.

Lemma exposed_hideI A ox :
  exposed_hide A ox = exposed_hide (A `&` names ox) ox.
Proof.
case: ox => [x|] //=; rewrite /exposed_hide.
have -> : names (Some x : exposed T) = names x by [].
by rewrite /fdisjoint -fsetIA fsetIid.
Qed.

Lemma exposed_hideU A1 A2 ox :
  exposed_hide A1 (exposed_hide A2 ox) = exposed_hide (A1 `|` A2) ox.
Proof.
case: ox => [x|] //=; rewrite /exposed_hide fdisjointUl.
by case: (A2 `#` _); rewrite ?andbT ?andbF.
Qed.

Lemma exposed_hide0 ox : exposed_hide fset0 ox = ox.
Proof. by case: ox => [x|] //=; rewrite /exposed_hide fdisjoint0s. Qed.

Lemma exposed_hideP A ox : A `#` names (exposed_hide A ox).
Proof.
have e0 : names (None : exposed T) = fset0 by [].
case: ox => [x|]; rewrite /exposed_hide; last by rewrite e0 fdisjoints0.
by case: ifP => [dis|_]; [exact: dis|rewrite e0 fdisjoints0].
Qed.

HB.instance Definition _ :=
  DecNominal_isRestriction.Build
    (exposed T) _ exposed_hideI exposed_hideU exposed_hide0 exposed_hideP.

End ExposedRestriction.

HB.instance Definition _ (T : decNominalOrdType) :=
  Restriction.on (exposed T).

(** ** The free restriction type

    [restr T] is the quotient of [{fset name} * T] by [restr_rel]: [(A1, x1)]
    and [(A2, x2)] denote the same restricted value when some permutation
    [s] maps [x1] to [x2], fixes the free names of [x1], and maps its hidden
    names to hidden names of [x2].  The names of [x1] are not computable
    when [T] is only a [nominalType], so they are described relative to a
    support [N] of [x1]: [s] fixes [N `\` A1] and maps the names of [N] in
    [A1] exactly to names in [A2].  The quotient is a nominal type; when [T]
    is a [decNominalOrdType], it is also decidable and ordered. *)

Section RestrRel.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.

Implicit Types (s : {fperm name}) (A N : {fset name}) (x : T).
Implicit Types (p q : {fset name} * T).

Definition restr_rel p q :=
  exists s N, [/\ supp p.2 N, finsupp s `#` N `\` p.1,
                  forall n, n \in N -> (n \in p.1) = (s n \in q.1) &
                  rename s p.2 = q.2].

Lemma restr_rel_fix s N A n :
  finsupp s `#` N `\` A -> n \in N -> n \notin A -> s n = n.
Proof.
move=> dis nN nA; apply/finsuppPn/negP => /(fdisjointP dis).
by rewrite in_fsetD nA nN.
Qed.

Lemma restr_rel_refl : Reflexive restr_rel.
Proof.
move=> p; have [N fsN] := nominalP p.2; exists 1, N; split.
- exact: fsN.
- by rewrite finsupp1 fdisjoint0s.
- by move=> n _; rewrite fperm1.
by rewrite rename1.
Qed.

Lemma restr_rel_sym : Symmetric restr_rel.
Proof.
move=> p q; case=> s [N [fsN dis inN e]].
exists s^-1, (rename s N); split.
- by rewrite -e renamefsE; apply: supp_rename.
- rewrite finsupp_inv; apply/fdisjointP => m ms.
  rewrite in_fsetD negb_and negbK mem_renamefs.
  have [mN|] := boolP (s^-1 m \in N); last by rewrite orbT.
  have em : s (s^-1 m) = m by exact: fpermKV.
  have [mp|mp] := boolP (s^-1 m \in p.1).
    by rewrite -[X in X \in q.1]em -inN // mp.
  have mm : s^-1 m = m by rewrite -[RHS]em (restr_rel_fix dis mN mp).
  by move: ms; rewrite mem_finsupp -[X in s X]mm em eqxx.
- by move=> m; rewrite mem_renamefs => mN; rewrite inN // fpermKV.
- by rewrite -e renameK.
Qed.

Lemma restr_rel_trans : Transitive restr_rel.
Proof.
move=> p q r; case=> s [N [fsN dis inN e]] [t [M [fsM dist inM e']]].
exists (t * s), (N `&` rename s^-1 M); split.
- apply: suppI fsN _; rewrite -(renameK s p.2) e renamefsE.
  exact: supp_rename.
- apply/fdisjointP => n; rewrite mem_finsupp fpermM /= in_fsetD in_fsetI.
  rewrite mem_renamefs fperm_invK => h; apply/negP.
  case/andP => np /andP [nN snM]; move: h.
  have sn : s n = n := restr_rel_fix dis nN np.
  have nq : n \notin q.1 by rewrite -sn -inN.
  by rewrite sn (restr_rel_fix dist _ nq) ?eqxx // -sn.
- move=> n; rewrite in_fsetI mem_renamefs fperm_invK => /andP [nN snM].
  by rewrite fpermM /= inN // inM.
- by rewrite -renameA e.
Qed.

Lemma restr_rel_rename r p q :
  restr_rel p q -> restr_rel (rename r p) (rename r q).
Proof.
case=> s [N [fsN dis inN e]].
exists (r * s * r^-1), (rename r N); split => /=.
- by rewrite renamefsE; apply: supp_rename.
- rewrite finsuppJ; apply/fdisjointP => _ /imfsetP [n ns ->].
  rewrite in_fsetD (mem_renamefs r p.1) (mem_renamefs r N) fpermK -in_fsetD.
  exact: (fdisjointP dis).
- move=> m mN; rewrite mem_renamefs in mN.
  rewrite fpermM /= fpermM /= (mem_renamefs r p.1) mem_renamefsE.
  exact: inN.
- rewrite -e renameA -fperm_mulA fperm_mulVs fperm_muls1.
  by rewrite renameA.
Qed.

#[export] Instance restr_rel_equiv : Equivalence restr_rel.
Proof.
by split; [exact: restr_rel_refl|exact: restr_rel_sym|exact: restr_rel_trans].
Qed.

#[export] Instance restr_rel_eqvar : Equivariant restr_rel.
Proof. exact/eqvar_relI/restr_rel_rename. Qed.

(** [restr T] wraps the quotient in a record, so that it does not unfold to
    [quot]. *)

Record restr := RestrQ { restr_quot : quot restr_rel }.

End RestrRel.

Canonical restr_eqv (T : nominalType) := EqvarEquiv (@restr_rel T).

Arguments restr T%_type_scope.
Arguments RestrQ {T} restr_quot.
Arguments restr_quot {T} r.

HB.lock Definition restr_rename (T : nominalType) s (xx : restr T) :=
  RestrQ (rename s (restr_quot xx)).

Section RestrInstances.

Variable T : nominalType.

Local Abbreviation restr_rename := (@restr_rename T).

HB.instance Definition _ := hasRenaming.Build (restr T) restr_rename.

Lemma restr_rename1 : ren_left_id (restr T).
Proof. by case=> q; rewrite /rename /= restr_rename.unlock rename1. Qed.

Lemma restr_renameA : ren_associative (restr T).
Proof. by move=> s1 s2 [q]; rewrite /rename /= restr_rename.unlock renameA. Qed.

HB.instance Definition _ :=
  isRenaming.Build (restr T) restr_rename1 restr_renameA.

Lemma rename_RestrQ s q : rename s (RestrQ q) = RestrQ (rename s q).
Proof. by rewrite /rename /= restr_rename.unlock. Qed.

Lemma restr_nominalP (xx : restr T) : exists N, supp xx N.
Proof.
case: xx => q; have [N fs_q] := nominalP q; exists N => s dis.
by rewrite /rename /= restr_rename.unlock fs_q.
Qed.

HB.instance Definition _ := Renaming_isNominal.Build (restr T) restr_nominalP.

End RestrInstances.

HB.lock Definition Restr (T : nominalType) (A : {fset name}) (x : T) :
  restr T := RestrQ (Quot (A, x)).

Section RestrNominal.

Local Open Scope fset_scope.

Variable T : nominalType.

Implicit Types (s : {fperm name}) (A : {fset name}) (x : T).

Lemma Restr_eqE A1 x1 A2 x2 :
  Restr A1 x1 = Restr A2 x2 <-> restr_rel (A1, x1) (A2, x2).
Proof.
rewrite Restr.unlock; have := @QuotE _ (@restr_rel T) _ (A1, x1) (A2, x2).
by case=> e1 e2; split=> [/(f_equal restr_quot)/e1|/e2 ->].
Qed.

Lemma restr_ind (P : restr T -> Prop) :
  (forall A x, P (Restr A x)) -> forall xx, P xx.
Proof.
move=> PR [q]; elim/(@quot_ind _ (@restr_rel T)): q => - [A x].
by move: (PR A x); rewrite Restr.unlock.
Qed.

Lemma rename_Restr s A x :
  rename s (Restr A x) = Restr (rename s A) (rename s x).
Proof. by rewrite Restr.unlock /rename /= restr_rename.unlock rename_Quot. Qed.

#[global] Instance Restr_eqvar : Equivariant (@Restr T).
Proof. by apply: eqvarIf2 => s A x; rewrite rename_Restr. Qed.

(** The restricted names are fresh for [Restr A x], and so are the names
    fresh for [x]; there are no others. *)

Lemma supp_Restr A x N : supp x N -> supp (Restr A x) (N `\` A).
Proof.
move=> fsx s dis; rewrite rename_Restr; apply/esym/Restr_eqE.
by exists s, N; split=> //= n _; rewrite mem_renamefsE.
Qed.

Lemma fresh_for_Restr a A x :
  fresh_for a (Restr A x) <-> a \in A \/ fresh_for a x.
Proof.
split=> [[N fsN aN]|]; last first.
  case=> [aA|[N fsx aN]].
    have [N fsx] := nominalP x; exists (N `\` A); first exact: supp_Restr.
    by rewrite in_fsetD aA.
  exists (N `\` A); first exact: supp_Restr.
  by rewrite in_fsetD (negbTE aN) andbF.
have [aA|aA] := boolP (a \in A); [by left|right].
have [Nx fsx] := nominalP x; move: (fresh _) (freshP (N `|` Nx)) => b.
rewrite in_fsetU negb_or => /andP [bN bNx].
have e : Restr A x = Restr (rename (fperm2 a b) A) (rename (fperm2 a b) x).
  by rewrite -rename_Restr fresh_for_swap //; exists N.
case/Restr_eqE: e => s [N1 [fsN1 /= dis1 _ e1]].
have ay : fresh_for a (rename (fperm2 a b) x).
  rewrite -[a in fresh_for a _](fperm2R a b).
  by apply/fresh_for_rename; exists Nx.
have [aN1|aN1] := boolP (a \in N1); last by exists N1.
have sa : s a = a by apply: (restr_rel_fix dis1).
by move: ay; rewrite -e1 -[a in fresh_for a _]sa => /fresh_for_rename.
Qed.

End RestrNominal.

Section FreeRestr.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.

Implicit Types (A D : {fset name}) (x : T).

Record prerestr := PreRestr_ {
  prval :> {fset name} * T;
  _ : prval.1 `<=` names prval.2
}.

Instance prerestr_pred_eqvar :
  Equivariant (fun p : {fset name} * T => p.1 `<=` names p.2).
Proof. solve_equivariant. Qed.

HB.instance Definition _ := [isSub for prval].
HB.instance Definition _ := [Equality of prerestr by <:].
HB.instance Definition _ := [Choice of prerestr by <:].
HB.instance Definition _ := [Ord of prerestr by <:].
HB.instance Definition _ :=
  isSubDecNominal.Build ({fset name} * T)%type _  prerestr _.

Definition PreRestr A x :=
  @PreRestr_ (A `&` names x, x) (fsubsetIr _ _).

Arguments PreRestr : simpl never.

Instance PreRestr_eqvar : Equivariant PreRestr.
Proof. solve_equivariant. Qed.

Definition prerestr_op (p : prerestr) := (val p).1.

Lemma prerestr_opE A x : prerestr_op (PreRestr A x) = A `&` names x.
Proof. by []. Qed.

Global Instance prerestr_op_eqvar : Equivariant prerestr_op.
Proof. solve_equivariant. Qed.

Local Abbreviation restr := (restr T).
Local Abbreviation Restr := (@Restr T).

Implicit Types (s : {fperm name}) (xx : restr).

(** With computable names, [restr_rel] has a simpler characterization,
    which coincides with equality of the corresponding [bound] values. *)

Lemma restr_relP A1 x1 A2 x2 :
  restr_rel (A1, x1) (A2, x2) <->
  exists2 s : {fperm name},
    finsupp s `#` names x1 `\` A1 &
    (rename s (A1 `&` names x1), rename s x1) = (A2 `&` names x2, x2).
Proof.
split.
- case=> s [N [/= fsN dis inN e]].
  have sub : names x1 `<=` N by apply/names_fsubsetP.
  exists s; first by apply: fdisjointSr dis; exact: fsetSD.
  congr pair => //; apply/eq_fset => n.
  rewrite mem_renamefs !in_fsetI -e -[names (rename s x1)]rename_funEV.
  rewrite mem_renamefs.
  case: (boolP (s^-1 n \in names x1)) => nx; rewrite ?andbF ?andbT //.
  by rewrite (inN _ (fsubsetP sub _ nx)) fpermKV.
- case=> s dis [eA e]; exists s, (names x1); split => //=.
  + exact: supp_names.
  + move=> n nx; apply/idP/idP => h.
      have : s n \in rename s (A1 `&` names x1).
        by rewrite mem_renamefsE in_fsetI h nx.
      by rewrite eA in_fsetI => /andP [].
    have : s n \in A2 `&` names x2.
      by rewrite in_fsetI h -e -[names _]rename_funEV mem_renamefsE nx.
    by rewrite -eA mem_renamefsE in_fsetI => /andP [].
Qed.

Lemma Restr_eqP A1 x1 A2 x2 :
  (exists2 s : {fperm name},
     finsupp s `#` names x1 `\` A1 &
     (rename s (A1 `&` names x1), rename s x1) =
     (A2 `&` names x2, x2))
  <-> Restr A1 x1 = Restr A2 x2.
Proof.
by split=> [/restr_relP/Restr_eqE|/Restr_eqE/restr_relP].
Qed.

Lemma Restr_bindE A1 x1 A2 x2 :
  Restr A1 x1 = Restr A2 x2 <->
  bind (PreRestr A1 x1) = bind (PreRestr A2 x2) :> bound prerestr_op.
Proof.
split.
- case/Restr_eqP=> s dis [e1 e2]; rewrite -bind_eqP prerestr_opE.
  exists s; last by apply/val_inj; congr pair.
  rewrite -names_val /= fsetDUl /= namesfsnE fsetDv fset0U.
  by rewrite fsetDIr fsetDv fsetU0.
- move=> h; apply/Restr_eqP; move: h; rewrite -bind_eqP prerestr_opE.
  rewrite -!names_val /= namespE /= fsetDUl /= namesfsnE fsetDv fset0U.
  rewrite fsetDIr fsetDv fsetU0=> - [s dis /(congr1 val) /= <-].
  by exists s.
Qed.

Lemma to_bound_subproof (p q : {fset name} * T) :
  restr_rel p q ->
  bind (PreRestr p.1 p.2) = bind (PreRestr q.1 q.2) :> bound prerestr_op.
Proof. by case: p q => [A1 x1] [A2 x2] /= /Restr_eqE/Restr_bindE. Qed.

(** The injection into [bound], which transfers the names and the
    eliminator of [bound] to [restr]. *)

Definition to_bound (xx : restr) : bound prerestr_op :=
  quot_rec to_bound_subproof (restr_quot xx).

Lemma to_boundE A x : to_bound (Restr A x) = bind (PreRestr A x).
Proof. by rewrite Restr.unlock /to_bound quot_recE. Qed.

Lemma to_bound_inj : injective to_bound.
Proof.
elim/restr_ind => A1 x1; elim/restr_ind => A2 x2.
by rewrite !to_boundE => /Restr_bindE.
Qed.

Lemma to_bound_eqvar : Equivariant to_bound.
Proof.
have eq_f : Equivariant (quot_rec to_bound_subproof).
  by apply: (@quot_rec_eqvar _ (restr_eqv T)); solve_equivariant.
apply/eqvarIf => s [q].
by rewrite rename_RestrQ /to_bound (rename_funEV eq_f).
Qed.

#[local] Existing Instance to_bound_eqvar.

(** Equality, choice and order, from canonical representatives. *)

Definition restr_eqb (p q : {fset name} * T) :=
  bind (PreRestr p.1 p.2) == bind (PreRestr q.1 q.2) :> bound prerestr_op.

Lemma restr_eqbP p q : reflect (restr_rel p q) (restr_eqb p q).
Proof.
case: p q => [A1 x1] [A2 x2]; apply: (iffP eqP).
- by move=> /Restr_bindE/Restr_eqE.
- by move=> /Restr_eqE/Restr_bindE.
Qed.

Definition restr_repr (xx : restr) : {fset name} * T :=
  qrepr restr_eqbP (restr_quot xx).

Lemma restr_reprK : cancel restr_repr (fun p => Restr p.1 p.2).
Proof.
case=> q; rewrite Restr.unlock -surjective_pairing; congr RestrQ.
exact: (qreprK restr_eqbP q).
Qed.

HB.instance Definition _ := Equality.copy restr (can_type restr_reprK).
HB.instance Definition _ := Choice.copy restr (can_type restr_reprK).
HB.instance Definition _ : hasOrd restr := CanHasOrd restr_reprK.

End FreeRestr.

HB.lock Definition restr_names (T : decNominalOrdType) (xx : restr T) :=
  names (to_bound xx).

Section FreeRestr.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.

Implicit Types (A D : {fset name}) (x : T).

Local Abbreviation restr := (restr T).
Local Abbreviation Restr := (@Restr T).
Local Abbreviation restr_names := (@restr_names T).
Local Abbreviation prerestr := (prerestr T).
Local Abbreviation prerestr_op := (@prerestr_op T).
Local Abbreviation to_bound := (@to_bound T).

Implicit Types (s : {fperm name}) (xx : restr).

#[local] Existing Instance to_bound_eqvar.

Lemma restr_namesP xx : minsupp xx (restr_names xx).
Proof.
have := namesP (to_bound xx); rewrite restr_names.unlock app_minsupp_eqv //.
exact: to_bound_inj.
Qed.

HB.instance Definition _ := Nominal_isDecNominal.Build restr restr_namesP.

Lemma RestrI A x : Restr A x = Restr (A `&` names x) x.
Proof.
apply/Restr_eqE; exists 1, (names x); split=> /=.
- exact: supp_names.
- by rewrite finsupp1 fdisjoint0s.
- by move=> n nx; rewrite fperm1 in_fsetI nx andbT.
by rewrite rename1.
Qed.

Lemma Restr_eqPs A1 x1 A2 x2 :
  (exists s, [/\ finsupp s `#` names x1 `\` A1,
                 finsupp s `<=` A1 `|` A2 &
                 (rename s (A1 `&` names x1), rename s x1) =
                 (A2 `&` names x2, x2)])
  <-> Restr A1 x1 = Restr A2 x2.
Proof.
rewrite Restr_bindE /prerestr_opE /=; split.
- case=> s [dis sub [e1 e2]]; rewrite -bind_eqP.
  exists s; last by apply/val_inj; congr pair.
  rewrite -names_val /= fsetDUl /= namesfsnE fsetDv fset0U.
  by rewrite fsetDIr fsetDv fsetU0.
- rewrite -bind_eqPs -!names_val /= namespE /= fsetDUl /= namesfsnE.
  rewrite fsetDv fset0U fsetDIr fsetDv fsetU0.
  case=> s [dis sub /(congr1 val) /= <-].
  exists s; split=> //; apply: fsubset_trans; first exact: sub.
  by rewrite fsetUSS // fsubsetIl.
Qed.

CoInductive urestr_spec D A x : {fset name} * T -> Prop :=
| URestrSpec s
  of D `#` rename s A
  & finsupp s `#` names x `\` A
  & finsupp s `#` D
  : urestr_spec D A x (rename s A, rename s x).

Lemma urestrP D A x :
  D `#` A ->
  A `<=` names x ->
  urestr_spec D A x (val (unbind D (to_bound (Restr A x)))).
Proof.
move=> dis /fsetIidPl e; move: (unbindP D (to_bound (Restr A x))).
rewrite to_boundE.
case: ubindP; first by rewrite /= /prerestr_op /= e.
move=> //= s; rewrite -names_val /prerestr_op /= e.
rewrite {1}/names /= fsetDUl /= namesfsnE fsetDv fset0U.
move=> dis_s sub disD; exact: URestrSpec.
Qed.

Lemma urestrP0 A x :
  A `<=` names x ->
  urestr_spec fset0 A x (val (unbind fset0 (to_bound (Restr A x)))).
Proof. exact: urestrP (fdisjoint0s _). Qed.

CoInductive restr_spec D : restr -> Prop :=
| RestrSpec A x of D `#` A & A `<=` names x
  : restr_spec D (Restr A x).

Lemma restrP D xx : restr_spec D xx.
Proof.
case: (unbind D (to_bound xx)) (unbindK D (to_bound xx))
  (unbindP D (to_bound xx)) => - [A x] /= sub e dis.
have -> : xx = Restr A x.
  apply: to_bound_inj; rewrite to_boundE -e; congr bind.
  by apply: val_inj => /=; rewrite (fsetIidPl sub).
exact: RestrSpec.
Qed.

Lemma namesrE A x : names (Restr A x) = names x `\` A.
Proof.
rewrite -[RHS]fset0U -(fsetDv (names x)) -fsetDIr fsetIC RestrI.
move: (A `&` names x) (fsubsetIr A (names x))=> {} A subA.
rewrite {1}/names /= restr_names.unlock to_boundE.
rewrite namesbE /= /prerestr_op /= -names_val fsetDUl /=.
by rewrite namesfsnE fsetDv fset0U fsetIC fsetDIr fsetDv fset0U.
Qed.

Section Elim.

Variable S : restrType.
Variable f : T -[fs]-> S.

Definition g : prerestr -[fs]-> S :=
  fun[fs] px => hide (val px).1 (f (val px).2).

Lemma g_binds N px :
  supp g N ->
  N `#` prerestr_op px ->
  names (g px) `#` prerestr_op px.
Proof.
rewrite /prerestr_op; case: px => [[Ax x] /= xP] f'_N dis.
by rewrite fdisjoint_sym hideP.
Qed.

Definition elimr (xx : restr) : S :=
  elimb g_binds (to_bound xx).

Lemma elimrE (Af Ax : {fset name}) [x] :
  supp f Af ->
  Af `#` Ax ->
  elimr (Restr Ax x) = hide Ax (f x).
Proof.
move=> fs_f dis; have fs_g: supp g Af.
  move=> s s_Af; apply/fsfun_val_inj.
  apply: funER; case => [[Ay y] /= yP]; solve_rename_eq.
rewrite /elimr to_boundE (elimbE _ _ fs_g).
  by rewrite /prerestr_op /= (fdisjointSr _ dis) // fsubsetIl.
rewrite /g /= [LHS]hideI [RHS]hideI; congr hide.
apply/eqP; rewrite eqEfsubset -[Ax `&` _ `&` _]fsetIA fsetIS ?fsubsetIr //=.
have fx_ub: names (f x) `<=` Af `|` names x.
  apply/names_fsubsetP; apply: app_supp.
  - rewrite supp_eqv_inj //; first exact: fsfun_val_inj.
    apply: suppS fs_f; exact: fsubsetUl.
  - exact/names_fsubsetP/fsubsetUr.
rewrite fsetIA fsubsetI fsubsetIr andbT -[Ax `&` names x]fset0U.
by rewrite -(fdisjoint_fsetI0 dis) [Af `&` Ax]fsetIC -fsetIUr fsetIS.
Qed.

End Elim.

End FreeRestr.

Module FreeRestrRestr.

Section Def.

Variables T : decNominalOrdType.

Open Scope fset_scope.
Open Scope fperm_scope.

Implicit Types (A : {fset name}) (x : T) (xx : restr T).

Definition hide A xx :=
  let: (A', x) := val (unbind fset0 (to_bound xx)) in
  Restr (A `|` A') x.

Lemma hideE A A' x : hide A (Restr A' x) = Restr (A `|` A') x.
Proof.
rewrite /hide (RestrI A') (RestrI (_ `|` _)) fsetIUl.
move: (A' `&` names x) (fsubsetIr A' (names x)) => /= {} A' subA'.
case: (urestrP0 subA')=> s _ dis _.
rewrite -{1}(renameKV s A) -!rename_funEV2 supp_names.
  rewrite namesrE fsetUC fdisjoint_sym; rewrite fdisjoint_sym in dis.
  by apply: fdisjointSl dis; rewrite -fsetDDl fsubDset fsubsetUr.
rewrite [LHS]RestrI fsetIUl (fsetIidPl subA') -(fsetID (names x) A').
rewrite ![_ `|` _ `\` _]fsetUC !fsetIUr -!fsetUA !fsetIA.
rewrite !(fsetUidPr (fsubsetIr _ A')) -[_ `&` _](renameK s).
rewrite [rename _ (_ `&` _)]rename_funEV2.
rewrite renameKV [rename s _]renameJ ?namesfsnE // renameJ //.
rewrite finsupp_inv fdisjoint_sym namesfsnE; rewrite fdisjoint_sym in dis.
apply: fdisjointSl dis; exact: fsubsetIr.
Qed.

Instance hide_eqvar : Equivariant hide.
Proof.
apply/eqvarIf2 => /= s A xx; case/(restrP fset0): xx=> A' x _ sub.
rewrite rename_funEV2 !hideE; solve_rename_eq.
Qed.

Lemma hideI A xx : hide A xx = hide (A `&` names xx) xx.
Proof.
case/(restrP fset0): xx => A' x _ sub; rewrite !hideE.
rewrite namesrE [LHS]RestrI fsetIUl (fsetIidPl sub); congr Restr.
rewrite -{1}(fsetID (names x) A') [in A `&` _]fsetUC fsetIUr -fsetUA.
by rewrite fsetIA (fsetUidPr (fsubsetIr _ _)).
Qed.

Lemma hideU A1 A2 xx : hide A1 (hide A2 xx) = hide (A1 `|` A2) xx.
Proof.
by case/(restrP fset0): xx => A'' x _ _; rewrite !hideE fsetUA.
Qed.

Lemma hide0 xx : hide fset0 xx = xx.
Proof.
by case/(restrP fset0): xx => A x _ sub; rewrite hideE fset0U.
Qed.

Lemma hideP A xx : A `#` names (hide A xx).
Proof.
case/(restrP fset0): xx => A' x _ sub.
rewrite hideE namesrE fdisjoint_sym; apply/fsetDidPl.
by rewrite fsetDDl -fsetUA [A' `|` _]fsetUC fsetUA fsetUid.
Qed.

End Def.

End FreeRestrRestr.

HB.instance Definition _ (T : decNominalOrdType) :=
  DecNominal_isRestriction.Build
    (restr T)
    (@FreeRestrRestr.hide_eqvar T)
    (@FreeRestrRestr.hideI T)
    (@FreeRestrRestr.hideU T)
    (@FreeRestrRestr.hide0 T)
    (@FreeRestrRestr.hideP T).

Section FreeRestrictionTheory.

Variable T : decNominalOrdType.
Local Open Scope fset_scope.
Local Open Scope fperm_scope.
Implicit Types (A : {fset name}) (x : T) (xx : restr T).

Lemma hiderE A A' x : hide A (Restr A' x) = Restr (A `|` A') x.
Proof. exact: FreeRestrRestr.hideE. Qed.

Lemma names_hider A xx : names (hide A xx) = names xx `\` A.
Proof.
case/(restrP fset0): xx=> A' x _ sub.
by rewrite hiderE !namesrE fsetDDl fsetUC.
Qed.

Section Elim.

Variable S : restrType.
Implicit Types f : T -[fs]-> S.

Lemma elimrEeq f Ax x :
  Equivariant f ->
  elimr f (Restr Ax x) = hide Ax (f x).
Proof.
by move=> /equivariantP fsf; rewrite (elimrE fsf) // fdisjoint0s.
Qed.

Lemma elimr_eqfun (f : T -[eq]-> S) Ax x :
  elimr f (Restr Ax x) = hide Ax (f x).
Proof. exact: elimrEeq (eqfun_eqvar f). Qed.

Lemma hide_elimr (f : T -[fs]-> S) A Af [xx] :
  supp f Af ->
  A `#` Af ->
  hide A (elimr f xx) = elimr f (hide A xx).
Proof.
move=> fsf dis.
case: (restrP (A `|` Af) xx) => Ax x.
rewrite fdisjointUl; case/andP => dis_A dis_f Ax_x.
rewrite (elimrE fsf) // hiderE hideU.
by rewrite (elimrE fsf) // fdisjointUr fdisjoint_sym dis.
Qed.

Lemma hide_elimr_eq (f : T -[fs]-> S) A xx :
  Equivariant f ->
  hide A (elimr f xx) = elimr f (hide A xx).
Proof.
by move=> /equivariantP fsf; rewrite (hide_elimr fsf) // fdisjoints0.
Qed.

#[global] Instance elimr_eqvar : Equivariant (@elimr T S).
Proof.
apply/eqvarIf2 => /= s f xx; have [Af fsf] := nominalP f.
case: (restrP Af xx) => Ax x dis Ax_x.
rewrite (elimrE fsf) //.
have -> : rename s (Restr Ax x) = Restr (rename s Ax) (rename s x).
  solve_rename_eq.
have fsf' : supp (rename s f) (rename s Af) by exact: supp_rename.
have e_dis : (rename s Af `#` rename s Ax) = (Af `#` Ax).
  rewrite -[RHS](renameT s). solve_rename_eq.
move: (dis); rewrite -e_dis => dis'.
rewrite (elimrE fsf') //; solve_rename_eq.
Qed.

End Elim.

Lemma Restr_eq0 A x1 x2 :
  Restr fset0 x1 = Restr A x2 -> x1 = x2 /\ A `#` names x1.
Proof.
case/Restr_eqP=> s.
rewrite fsetD0 fset0I renameJ ?namesfs0 ?fdisjoints0 // => dis.
by rewrite renameJ // /fdisjoint => - [-> ->]; split.
Qed.

Lemma Restr_inj : injective (@Restr T fset0).
Proof. by move=> x1 x2 /Restr_eq0 [? _]. Qed.

End FreeRestrictionTheory.

Section TrivialFreeRestriction.

Variable (T : trivialNominalOrdType).

Implicit Types (s : {fperm name}) (A : {fset name}) (x : T) (xx : restr T).

Lemma restr_renameT s xx : rename s xx = xx.
Proof.
case/(restrP fset0): xx => A x _; rewrite namesT fsubset0 => /eqP ->.
by rewrite -[x in RHS](renameT s); solve_rename_eq.
Qed.

HB.instance Definition _ :=
  DecNominal_isTrivial.Build (restr T) restr_renameT.

End TrivialFreeRestriction.

Section Iso.

Variable T : decNominalOrdType.

Definition orestr_body : option T -[eq]-> option (restr T) :=
  fun[eq] x => omap (Restr fset0) x.

Definition orestr (xx : restr (option T)) : option (restr T) :=
  elimr orestr_body xx.

Lemma orhide A xx : orestr (hide A xx) = hide A (orestr xx).
Proof. by rewrite /orestr hide_elimr_eq. Qed.

Lemma orestrE A x : orestr (Restr A x) = hide A (omap (Restr fset0) x).
Proof. by rewrite /orestr elimrEeq. Qed.

Lemma rename_orestr : Equivariant orestr.
Proof. rewrite /orestr; solve_equivariant. Qed.

End Iso.

Section Mapr.

Variables T S : decNominalOrdType.
Implicit Types (x : T) (xx : restr T).

Definition mapr_body : (T -[fs]-> S) -[eq]-> T -[fs]-> restr S :=
  fun[eq] f => fun[fs] x => Restr fset0 (f x).

Local Open Scope fset_scope.

Definition mapr (f : T -[fs]-> S) : restr T -> restr S :=
  elimr (mapr_body f).

Lemma mapr_body_supp f N : supp f N -> supp (mapr_body f) N.
Proof. exact: app_supp_eqv. Qed.

Lemma maprE f Af A [x] :
  supp f Af -> Af `#` A -> mapr f (Restr A x) = Restr A (f x).
Proof.
move=> fs_f dis; rewrite /mapr (elimrE (mapr_body_supp fs_f)) //.
by rewrite hiderE fsetU0.
Qed.

Lemma maprEeq f A x : Equivariant f -> mapr f (Restr A x) = Restr A (f x).
Proof. by move=> eq_f; rewrite (@maprE f fset0) ?fdisjoint0s. Qed.

Lemma mapr_eqfun (f : T -[eq]-> S) A x : mapr f (Restr A x) = Restr A (f x).
Proof. exact: maprEeq (eqfun_eqvar f). Qed.

Global Instance mapr_eqvar : Equivariant mapr.
Proof. solve_equivariant. Qed.

End Mapr.

Section MaprProperties.

Variables T S R : decNominalOrdType.
Local Open Scope fset_scope.

Lemma mapr_id xx : mapr (fun[eq] x : T => x) xx = xx.
Proof. by case/(restrP fset0): xx => A x _ _; rewrite maprEeq. Qed.

Lemma mapr_comp (g : S -[fs]-> R) (f : T -[fs]-> S) xx :
  mapr (fun[fs] x => g (f x)) xx = mapr g (mapr f xx).
Proof.
have [Nf fs_f] := nominalP f; have [Ng fs_g] := nominalP g.
match goal with
| |- mapr ?h _ = _ => have fs_gf : supp h (Nf `|` Ng) by solve_supp
end.
case/(restrP (Nf `|` Ng)): xx => A x; rewrite fdisjointUl => /andP [df dg] _.
by rewrite (maprE fs_gf) ?fdisjointUl ?df ?dg // (maprE fs_f) // (maprE fs_g).
Qed.

Lemma hide_mapr (f : T -[fs]-> S) Af A [xx] :
  supp f Af -> A `#` Af -> hide A (mapr f xx) = mapr f (hide A xx).
Proof. move=> fs_f dis; apply: hide_elimr (mapr_body_supp fs_f) dis. Qed.

End MaprProperties.

Section MaprE0.

Variables T S : decNominalOrdType.
Local Open Scope fset_scope.

Lemma elimrE0 (R : restrType) (f : T -[fs]-> R) x :
  elimr f (Restr fset0 x) = f x.
Proof.
have [N fs_f] := nominalP f.
by rewrite (elimrE fs_f) ?fdisjoints0 // hide0.
Qed.

Lemma maprE0 (f : T -[fs]-> S) x : mapr f (Restr fset0 x) = Restr fset0 (f x).
Proof.
have [N fs_f] := nominalP f.
by rewrite (maprE fs_f) ?fdisjoints0.
Qed.

End MaprE0.

(** * Freshness quantifier *)

Section New.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : restrType.

Implicit Types (D : {fset name}) (f : name -[fs]-> T) (n : name).

(* Hiding a fresh name in [f n] does not depend on the choice of [n]. *)
Let hide_fresh (f : name -> T) D n1 n2 :
  supp f D -> n1 \notin D -> n2 \notin D ->
  hide (fset1 n1) (f n1) = hide (fset1 n2) (f n2).
Proof.
move=> fs_f n1_D n2_D.
have names_sub m : m \notin D -> names (hide (fset1 m) (f m)) `<=` D.
  move=> m_D; apply: fsubset_trans (names_hide _ _) _.
  rewrite fsubDset; apply/names_fsubsetP/app_supp.
  - exact: suppS (fsubsetUr _ _) fs_f.
  - by apply: suppS (fsubsetUl _ _) _; rewrite -namesnE; exact: supp_names.
have e1 : rename (fperm2 n1 n2) n1 = n2 by rewrite renamenE fperm2L.
have e2 : rename (fperm2 n1 n2) f = f by exact: supp_supp2 fs_f n1 n2 n1_D n2_D.
have /fsubsetP sub := names_sub _ n1_D.
rewrite -(@supp2_names _ (hide (fset1 n1) (f n1)) n1 n2).
- by apply: contra n1_D; apply: sub.
- by apply: contra n2_D; apply: sub.
- solve_rename_eq.
Qed.

(** [new f] binds a name [n] in [f n], where [n] is fresh for the support of
    [f] (cf. [newE]). *)

Lemma new_def f :
  {y | forall D n, supp f D -> n \notin D -> y = hide (fset1 n) (f n)}.
Proof.
apply: uchoose; have [D fs_f] := nominalP f.
have supp_val D' : supp f D' -> supp (fsfun_val f) D' by exact: app_supp_eqv.
exists (hide (fset1 (fresh D)) (f (fresh D))); split.
  move=> D' n fs_f' n_D'.
  apply: (hide_fresh (supp_val _ (suppI fs_f fs_f'))).
  - by rewrite in_fsetI (negbTE (freshP D)).
  - by rewrite in_fsetI (negbTE n_D') andbF.
by move=> y yP; rewrite (yP _ _ fs_f (freshP D)).
Qed.

Definition new f := sval (new_def f).

Lemma newE f D n : supp f D -> n \notin D -> new f = hide (fset1 n) (f n).
Proof. by rewrite /new; case: new_def => /= y yP; apply: yP. Qed.

Lemma new_freshE f n : fresh_for n f -> new f = hide (fset1 n) (f n).
Proof. by case=> D fsD nD; exact: newE fsD nD. Qed.

Lemma new_const (x : T) : new (fun[fs] _ => x) = x.
Proof.
have fs_f : supp (fun[fs] _ : name => x) (names x) by solve_supp.
rewrite (newE fs_f (freshP (names x))) hideD //=.
by rewrite fdisjoint_sym fdisjoints1 freshP.
Qed.

Global Instance new_eqvar : Equivariant new.
Proof.
apply/eqvarIf => s f; have [D fs_f] := nominalP f.
move: (fresh _) (freshP D) => n n_D.
have fs_f' : supp (rename s f) (rename s D).
  by rewrite renamefsE; exact: supp_rename.
have n_D' : rename s n \notin rename s D.
  by rewrite renamefsE renamenE mem_imfset_inj //; exact: fperm_inj.
rewrite (newE fs_f n_D) (newE fs_f' n_D'); solve_rename_eq.
Qed.

End New.

(** * Exposing restricted values *)

(** [expose] removes a restriction when restricting names has no effect, that
    is, when [T] is a [trivialRestrOrdType] (for example [nat], [bool] or
    [Prop]).  Note that types built from trivial ones, such as
    [{fset string}], do not have such an instance.  For arbitrary types, use
    [oexpose], which returns [None] when the restricted names occur in the
    value. *)

Section Trivial.

Local Open Scope fset_scope.

Variable T : trivialRestrOrdType.

Definition expose (xx : restr T) : T := elimr (fun[eq] x : T => x) xx.

Lemma exposeE A x : expose (Restr A x) = x.
Proof. by rewrite /expose elimrEeq hideT. Qed.

Lemma exposeE0 : cancel (Restr fset0) expose.
Proof. exact: exposeE. Qed.

Global Instance expose_eqvar : Equivariant expose.
Proof. rewrite /expose; solve_equivariant. Qed.

End Trivial.

Section OExpose.

Local Open Scope fset_scope.

Variable T : decNominalOrdType.

Definition oexpose (xx : restr T) : option T :=
  elimr (fun[eq] x : T => Some x : exposed T) xx.

Lemma oexposeE A x :
  oexpose (Restr A x) = if A `#` names x then Some x else None.
Proof. by rewrite /oexpose elimrEeq. Qed.

Lemma oexposeE0 : pcancel (Restr fset0) oexpose.
Proof. by move=> x; rewrite oexposeE fdisjoint0s. Qed.

Global Instance oexpose_eqvar : Equivariant oexpose.
Proof. rewrite /oexpose; solve_equivariant. Qed.

End OExpose.

(** * Elimination into trivial restriction types *)

(** When the target of [elimr] is trivial (e.g. [Prop]), restrictions have no
    effect on the result.  In particular, [elimr P] for [P : T -[fs]-> Prop]
    lifts a predicate to restricted values. *)

Section ElimrTrivial.

Local Open Scope fset_scope.

Variables (T : decNominalOrdType) (S : trivialRestrType).
Implicit Types (A : {fset name}) (x : T) (xx : restr T) (f : T -[fs]-> S).

Lemma elimrT f Af A [x] : supp f Af -> Af `#` A -> elimr f (Restr A x) = f x.
Proof. by move=> fs_f dis; rewrite (elimrE fs_f) // hideT. Qed.

Lemma elimr_hideT f Af A [xx] :
  supp f Af -> A `#` Af -> elimr f (hide A xx) = elimr f xx.
Proof. by move=> fs_f dis; rewrite -(hide_elimr fs_f) // hideT. Qed.

Lemma elimr_newT f (g : name -[fs]-> restr T) Af Ag n :
  supp f Af -> supp g Ag -> n \notin Af -> n \notin Ag ->
  elimr f (new g) = elimr f (g n).
Proof.
move=> fs_f fs_g nf ng; rewrite (newE fs_g ng) (elimr_hideT fs_f) //.
by rewrite fdisjoint_sym fdisjoints1.
Qed.

End ElimrTrivial.

Section ElimrProp.

Local Open Scope fset_scope.

Variable T : decNominalOrdType.
Implicit Types (P : T -[fs]-> Prop) (rx : restr T).

Lemma elimr_impl P1 P2 rx :
  (forall x, P1 x -> P2 x) -> elimr P1 rx -> elimr P2 rx.
Proof.
have [A1 fs1] := nominalP P1; have [A2 fs2] := nominalP P2.
case/(restrP (A1 `|` A2)): rx => /= A x.
rewrite fdisjointUl => /andP [dis1 dis2] _ H.
by rewrite (elimrT fs1) // (elimrT fs2) //; apply: H.
Qed.

End ElimrProp.

(** * Lifting arbitrary predicates *)

(** [allr P rx] holds when [P] holds for every representative of [rx].
    Unlike [elimr P], it makes sense for predicates [P] that are not finitely
    supported. *)

Section AllR.

Local Open Scope fset_scope.

Variable T : decNominalOrdType.
Implicit Types (P Q : T -> Prop) (A : {fset name}) (x : T) (rx : restr T).
Implicit Types (s : {fperm name}).

Definition allr P rx := forall A x, rx = Restr A x -> P x.

Lemma allrE P A x :
  allr P (Restr A x) <->
  (forall s : {fperm name}, finsupp s `#` names x `\` A -> P (rename s x)).
Proof.
split=> [H s dis|H A' x' /Restr_eqP [s dis [_ <-]]]; last exact: H.
apply: (H (rename s A)); rewrite -[LHS](@renameJ _ s) ?namesrE //.
solve_rename_eq.
Qed.

Lemma allr_rename P A x s :
  allr P (Restr A x) -> finsupp s `#` names x `\` A -> P (rename s x).
Proof. by move/allrE; apply. Qed.

Lemma allr_Restr P A x : allr P (Restr A x) -> P x.
Proof. by move=> H; apply: (H A). Qed.

Lemma allr_impl P Q rx : (forall x, P x -> Q x) -> allr P rx -> allr Q rx.
Proof. by move=> PQ H A x e; apply/PQ/(H A x e). Qed.

(** For equivariant predicates, [allr] coincides with [elimr]. *)

Lemma allr_elimr (P : T -[eq]-> Prop) rx : allr P rx <-> elimr P rx.
Proof.
case/(restrP fset0): rx => A x _ _; rewrite allrE elimr_eqfun hideT.
split=> [/(_ 1%fperm)|Px s _].
  by rewrite rename1; apply; rewrite finsupp1 fdisjoint0s.
have := rename_fsfunE s P x.
by rewrite (@rename0 _ s _ (eqfun_eqvar P)) renameT => ->.
Qed.

End AllR.

Section PLiftR2.

Local Open Scope fset_scope.

Variables T1 T2 : decNominalOrdType.

Implicit Types (A D N : {fset name}).
Implicit Types (R : T1 -[fs]-> T2 -[fs]-> Prop).

(** Lifting of a relation to pairs of restricted values that share their
    restricted names, which must be fresh for (some support of) [R].  This
    is the relation lifting (Barr extension) of [R] along the functor
    [restr].  The existential is essential: which restricted names of [rx1]
    and [rx2] are paired is not determined by the values themselves. *)

Definition pliftr2 R (rx1 : restr T1) (rx2 : restr T2) : Prop :=
  exists N A x1 x2,
    [/\ supp R N, N `#` A, rx1 = Restr A x1, rx2 = Restr A x2 & R x1 x2].

Local Definition rfst : T1 * T2 -[eq]-> T1 := fun[eq] p => p.1.
Local Definition rsnd : T1 * T2 -[eq]-> T2 := fun[eq] p => p.2.
Local Definition uncurryR R : T1 * T2 -[fs]-> Prop := fun[fs] p => R p.1 p.2.

(** The restricted names can always be chosen fresh for any given set. *)

Lemma pliftr2P D R rx1 rx2 :
  pliftr2 R rx1 rx2 ->
  exists A x1 x2,
    [/\ D `#` A, rx1 = Restr A x1, rx2 = Restr A x2 & R x1 x2].
Proof.
case=> N [A [x1 [x2 [fs_R dis -> -> H]]]].
have fs_R' : supp (uncurryR R) N by rewrite /uncurryR; solve_supp.
have e1 : Restr A x1 = mapr rfst (Restr A (x1, x2)) by rewrite maprEeq.
have e2 : Restr A x2 = mapr rsnd (Restr A (x1, x2)) by rewrite maprEeq.
have {}H : elimr (uncurryR R) (Restr A (x1, x2)).
  by rewrite (elimrT fs_R').
move: (Restr A (x1, x2)) e1 e2 H => rx12 -> ->.
case/(restrP (D `|` N)): rx12 => A' [y1 y2].
rewrite fdisjointUl => /andP [disD disR] _.
rewrite !maprEeq (elimrT fs_R') //= => H.
by exists A', y1, y2.
Qed.

Lemma pliftr2E0 R x1 x2 :
  pliftr2 R (Restr fset0 x1) (Restr fset0 x2) <-> R x1 x2.
Proof.
split=> [|H]; last first.
  have [N fs_R] := nominalP R.
  by exists N, fset0, x1, x2; split=> //; exact: fdisjoints0.
case=> N [A [y1 [y2 [_ _ e1 e2 H]]]].
by case/Restr_eq0: e1 => -> _; case/Restr_eq0: e2 => -> _.
Qed.

Lemma pliftr2_hide N A R rx1 rx2 :
  supp R N ->
  N `#` A ->
  pliftr2 R rx1 rx2 ->
  pliftr2 R (hide A rx1) (hide A rx2).
Proof.
move=> fs dis /(pliftr2P N) [B [x1 [x2 [disB -> -> H]]]].
exists N, (A `|` B), x1, x2; rewrite !hiderE; split=> //.
by rewrite fdisjointUr dis disB.
Qed.

Lemma pliftr2_intro N A R x1 x2 :
  supp R N ->
  N `#` A ->
  R x1 x2 ->
  pliftr2 R (Restr A x1) (Restr A x2).
Proof.
move=> fs dis x1x2; rewrite -[A]fsetU0 -!hiderE.
by apply: pliftr2_hide fs dis _; apply/pliftr2E0.
Qed.

Lemma pliftr2_supp N R : supp R N -> supp (pliftr2 R) N.
Proof.
move=> fs.
have key (s : {fperm name}) rx1 rx2 :
    finsupp s `#` N ->
    pliftr2 R rx1 rx2 ->
    pliftr2 R (rename s rx1) (rename s rx2).
  move=> s_N /(pliftr2P (finsupp s `|` N)) [A [x1 [x2 [dis -> -> H]]]].
  move: dis; rewrite fdisjointUl => /andP [disS disN].
  have eA : rename s A = A by apply: renameJ; rewrite namesfsnE.
  exists N, A, (rename s x1), (rename s x2); split=> //.
  - by rewrite -{2}eA; solve_rename_eq.
  - by rewrite -{2}eA; solve_rename_eq.
  have e : R (rename s x1) (rename s x2) = rename s (R x1 x2).
    by rewrite -!rename_fsfunE (fs s s_N).
  by rewrite e renameT.
move=> s s_N; apply: funER => rx1; apply: funER => rx2.
rewrite renameT; apply: PropE; split; first exact: key.
move=> H; rewrite -[rx1](renameK s) -[rx2](renameK s).
by apply: (key _ _ _ _ H); rewrite finsupp_inv.
Qed.

End PLiftR2.

Section PLiftR2Elim.

Local Open Scope fset_scope.

Variables T1 T2 S1 S2 : decNominalOrdType.


Lemma pliftr2_elimr (R1 : T1 -[fs]-> T2 -[fs]-> Prop)
    (R2 : S1 -[fs]-> S2 -[fs]-> Prop)
    (f1 : T1 -[fs]-> restr S1) (f2 : T2 -[fs]-> restr S2) rx1 rx2 :
  (forall x1 x2, R1 x1 x2 -> pliftr2 R2 (f1 x1) (f2 x2)) ->
  pliftr2 R1 rx1 rx2 ->
  pliftr2 R2 (elimr f1 rx1) (elimr f2 rx2).
Proof.
have [N2 fs2] := nominalP R2.
have [N3 fs3] := nominalP f1; have [N4 fs4] := nominalP f2.
move=> H /(pliftr2P (N2 `|` (N3 `|` N4))).
case=> A [x1 [x2 [+ -> -> x1x2]]].
rewrite !fdisjointUl => /and3P [d2 d3 d4].
rewrite (elimrE fs3) // (elimrE fs4) //.
exact: pliftr2_hide fs2 d2 (H _ _ x1x2).
Qed.

Lemma pliftr2_elimrL (P : T1 -[fs]-> Prop)
    (R1 : T1 -[fs]-> T2 -[fs]-> Prop) (R2 : S1 -[fs]-> S2 -[fs]-> Prop)
    (f1 : T1 -[fs]-> restr S1) (f2 : T2 -[fs]-> restr S2) rx1 rx2 :
  (forall x1 x2, P x1 -> R1 x1 x2 -> pliftr2 R2 (f1 x1) (f2 x2)) ->
  elimr P rx1 ->
  pliftr2 R1 rx1 rx2 ->
  pliftr2 R2 (elimr f1 rx1) (elimr f2 rx2).
Proof.
have [N1 fs1] := nominalP P; have [N2 fs2] := nominalP R2.
have [N3 fs3] := nominalP f1; have [N4 fs4] := nominalP f2.
move=> H HP /(pliftr2P (N1 `|` (N2 `|` (N3 `|` N4)))).
case=> A [x1 [x2 [+ e1 -> x1x2]]]; rewrite {}e1 in HP *.
rewrite !fdisjointUl => /and4P [d1 d2 d3 d4].
move: HP; rewrite (elimrT fs1) // => Px1.
rewrite (elimrE fs3) // (elimrE fs4) //.
exact: pliftr2_hide fs2 d2 (H _ _ Px1 x1x2).
Qed.

End PLiftR2Elim.

Section PLiftR2New.

Local Open Scope fset_scope.

Variables T1 T2 : decNominalOrdType.

Implicit Types (R : T1 -[fs]-> T2 -[fs]-> Prop).

Lemma pliftr2_new A1 A2 A3 R
    (f1 : name -[fs]-> restr T1) (f2 : name -[fs]-> restr T2) :
  supp R A1 ->
  supp f1 A2 ->
  supp f2 A3 ->
  (forall n,
     n \notin A1 ->
     n \notin A2 ->
     n \notin A3 ->
     pliftr2 R (f1 n) (f2 n)) ->
  pliftr2 R (new f1) (new f2).
Proof.
move=> fs1 fs2 fs3 H.
move: (fresh _) (freshP (A1 `|` (A2 `|` A3))) => n.
rewrite !in_fsetU !negb_or => /and3P [nin1 nin2 nin3].
rewrite (newE fs2 nin2) (newE fs3 nin3).
by apply: pliftr2_hide fs1 _ (H n nin1 nin2 nin3); rewrite fdisjoints1.
Qed.

Lemma elimr_pliftr2L (P : T1 -[fs]-> Prop) (rx1 : restr T1) (rx2 : restr T2) :
  elimr P rx1 ->
  pliftr2 (fun[fs] x1 => fun[fs] _ : T2 => P x1) rx1 rx2.
Proof.
have [A fs] := nominalP P.
match goal with
| |- _ -> pliftr2 ?h _ _ => have fs' : supp h A by solve_supp
end.
case/(restrP (A `|` names rx2)): rx1 => /= A1 x1.
rewrite fdisjointUl => /andP [dis11 dis21] sub1.
rewrite (elimrT fs) // => Px1.
case/(restrP (A `|` names x1)): rx2 dis21 => /= A2 x2.
rewrite fdisjointUl => /andP [dis2 dis12] sub2.
rewrite namesrE => dis21.
have {}dis21 : names x2 `#` A1.
  rewrite -[names x2](fsetID _ A2) fdisjointUl andbC dis21 /=.
  apply: (fdisjointSl (fsubsetIr (names x2) A2)).
  by rewrite fdisjoint_sym; exact: fdisjointSl sub1 dis12.
exists A, (A1 `|` A2), x1, x2; split=> //.
- by rewrite fdisjointUr dis11.
- rewrite [RHS]RestrI [LHS]RestrI fsetIUl (fsetIC A2).
  by rewrite (fdisjoint_fsetI0 dis12) fsetU0.
rewrite [RHS]RestrI [LHS]RestrI fsetIUl (fsetIC A1).
by rewrite (fdisjoint_fsetI0 dis21) fset0U.
Qed.

End PLiftR2New.

Definition restrE0 :=
  (elimrE0, oexposeE0, exposeE0, maprE0).
