(** Regression tests for the derivation machinery and the inference of
    equivariance and finite support.  This file is not part of the library
    build; it is compiled by [make check] and by [nix flake check]. *)

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap fperm.

From nominal Require Import nominal.

From Stdlib Require Import String RelationClasses.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope fset_scope.

(** * Deriving *)

(** A syntax with names, nested data and non-nominal arguments. *)

Inductive term :=
| Var of name
| App of term & term
| Lam of name & term
| Lit of nat
| Tup of seq name.

Definition term_indDef := [indDef for term_rect].
Canonical term_indType := IndType term term_indDef.

Definition term_hasDecEq := [derive hasDecEq for term].
HB.instance Definition _ := term_hasDecEq.
Definition term_hasChoice := [derive hasChoice for term].
HB.instance Definition _ := term_hasChoice.
Definition term_hasOrd := [derive hasOrd for term].
HB.instance Definition _ := term_hasOrd.
Definition term_hasIndDecNominal := [derive hasIndDecNominal for term].
HB.instance Definition _ := term_hasIndDecNominal.

Check (term : decNominalOrdType).

(** The derived operations compute structurally. *)

Lemma renametE s n t : rename s (Lam n t) = Lam (rename s n) (rename s t).
Proof. by []. Qed.

Lemma namestE n t : names (Lam n t) = names n `|` (names t `|` fset0).
Proof. by []. Qed.

Lemma names_example n m : n \in names (App (Var m) (Lam n (Lit 0))).
Proof. by rewrite /= !in_fsetU !namesnE !in_fset1 eqxx !orbT. Qed.

Lemma names_Var n : names (Var n) = fset1 n.
Proof. by rewrite (_ : names (Var n) = names n `|` fset0) // namesnE fsetU0. Qed.

Lemma names_Lit k : names (Lit k) = fset0.
Proof. by rewrite (_ : names (Lit k) = names k `|` fset0) // namesT fsetU0. Qed.

(** Renaming-only derivation. *)

Inductive rterm := RVar of name | RApp of rterm & rterm.

Definition rterm_indDef := [indDef for rterm_rect].
Canonical rterm_indType := IndType rterm rterm_indDef.

Definition rterm_hasIndRenaming := [derive hasIndRenaming for rterm].
HB.instance Definition _ := rterm_hasIndRenaming.

Check (rterm : renamingType).

Lemma rename_rterm s n m :
  rename s (RApp (RVar n) (RVar m)) = RApp (RVar (rename s n)) (RVar (rename s m)).
Proof. by []. Qed.

(** * Equivariance inference *)

(** Constructors. *)

Instance Var_eqvar : Equivariant Var.
Proof. solve_equivariant. Qed.

Instance App_eqvar : Equivariant App.
Proof. solve_equivariant. Qed.

Instance Lam_eqvar : Equivariant Lam.
Proof. solve_equivariant. Qed.

(** Non-recursive definitions are unfolded automatically. *)

Definition eta (n : name) (t : term) := Lam n (App t (Var n)).

Instance eta_eqvar : Equivariant eta.
Proof. solve_equivariant. Qed.

Definition is_var (t : term) : option name :=
  if t is Var n then Some n else None.

Instance is_var_eqvar : Equivariant is_var.
Proof. solve_equivariant. Qed.

(** Recursive definitions are handled by induction. *)

Fixpoint binders (t : term) : seq name :=
  match t with
  | Var _ | Lit _ | Tup _ => [::]
  | App t1 t2 => binders t1 ++ binders t2
  | Lam n t => n :: binders t
  end.

Instance binders_eqvar : Equivariant binders.
Proof. apply/eqvarIf => s; elim=> //= *; solve_rename_eq. Qed.

Fixpoint size_term (t : term) : nat :=
  match t with
  | App t1 t2 => (size_term t1 + size_term t2).+1
  | Lam _ t => (size_term t).+1
  | _ => 1
  end.

Lemma size_term_rename s t : size_term (rename s t) = size_term t.
Proof. by elim: t => //= [t1 -> t2 ->|n t ->]. Qed.

(** * Finite support inference *)

Lemma eta_supp n : supp (eta n) (names n).
Proof. solve_supp. Qed.

Lemma pair_supp n m (t : term) :
  supp (fun u : term => (App (Var n) u, eta m t)) (names n `|` names m `|` names t).
Proof. solve_supp. Qed.

Lemma has_supp n (f : term -[fs]-> term) :
  HasFinSupp (fun t => Lam n (f t)).
Proof. solve_supp. Qed.

(** Finitely supported and equivariant functions with inferred proofs. *)

Definition app_var (n : name) : term -[fs]-> term :=
  fun[fs] t => App (Var n) t.

Definition lam_fun : name -[eq]-> term -[fs]-> term :=
  fun[eq] n => fun[fs] t => Lam n t.

Lemma app_varE n t : app_var n t = App (Var n) t.
Proof. by []. Qed.

Lemma app_var_supp n : supp (app_var n) (names n).
Proof. solve_supp. Qed.

Lemma lam_fun_eqvar : Equivariant (lam_fun : name -[fs]-> _).
Proof. exact _. Qed.

Lemma lam_funE n t : lam_fun n t = Lam n t.
Proof. by []. Qed.

(** * Name restriction *)

Lemma mapr_app_var (n m : name) (t : term) :
  n != m ->
  mapr (app_var n) (Restr (fset1 m) t) = Restr (fset1 m) (App (Var n) t).
Proof.
move=> nm; rewrite (maprE (@app_var_supp n)) //.
by rewrite namesnE fdisjoint1s in_fset1.
Qed.

Lemma oexpose_var n : oexpose (Restr (fset1 n) (Var n)) = None.
Proof. by rewrite oexposeE names_Var fdisjoint1s in_fset1 eqxx. Qed.

Lemma oexpose_lit A k : oexpose (Restr A (Lit k)) = Some (Lit k).
Proof. by rewrite oexposeE names_Lit fdisjoints0. Qed.

Lemma expose_nat A (k : nat) : expose (Restr A k) = k.
Proof. exact: exposeE. Qed.

Lemma new_const_term (xx : restr term) : new (fun[fs] _ : name => xx) = xx.
Proof. by rewrite -[RHS](new_const xx); congr new; apply: fsfun_val_inj. Qed.

Lemma new_Lam (m : name) :
  new (fun[fs] n : name => Restr fset0 (Lam n (Var n))) =
  Restr (fset1 m) (Lam m (Var m)).
Proof.
have fs : supp (fun[fs] n : name => Restr fset0 (Lam n (Var n))) fset0.
  solve_supp.
by rewrite (newE fs (_ : m \notin fset0)) ?in_fset0 //= hiderE fsetU0.
Qed.

(** * Finite maps *)

(** Maps between [decNominalOrdType]s are [decNominalOrdType]s, so they can
    be nested and used as keys. *)

Check ({fmap term -> name} : decNominalOrdType).
Check ({fmap {fmap name -> term} -> {fset name}} : decNominalOrdType).

Definition env_bind (e : {fmap name -> term}) n := setm e n (Var n).

Instance env_bind_eqvar : Equivariant env_bind.
Proof. solve_equivariant. Qed.

Lemma env_lookup_supp (e : {fmap {fmap name -> term} -> term}) k :
  supp (e k) (names e `|` names k).
Proof. solve_supp. Qed.

Lemma names_env_bind (e : {fmap name -> term}) n :
  names (env_bind e n) `<=` names e `|` names n.
Proof. by apply/names_fsubsetP; solve_supp. Qed.

(** Regression test: this used to take ~25s because the instances for
    [T * S] were declared with [#[hnf]], which unfolded the derived order on
    pairs into a huge term that had to be unified with the original one. *)

Instance domm_pair_eqvar :
  Equivariant (fun m : {fmap name * nat -> nat} => domm m).
Proof. solve_equivariant. Qed.

(** Propositional equality is equivariant. *)

Lemma eq_term_eqvar : Equivariant (fun t1 t2 : term => t1 = t2).
Proof. solve_equivariant. Qed.

(** [pliftr2] takes curried relations between possibly different types. *)

Lemma pliftr2_eq_refl (rx : restr term) :
  pliftr2 (fun[fs] t1 : term => fun[fs] t2 : term => t1 = t2) rx rx.
Proof.
case/(restrP fset0): rx => A t _ _.
by apply: (@pliftr2_intro _ _ fset0); [solve_supp|exact: fdisjoint0s|].
Qed.

Lemma pliftr2_het (rx1 : restr term) (rx2 : restr name) :
  pliftr2 (fun[fs] t : term => fun[fs] n : name => t = Var n) rx1 rx2 ->
  pliftr2 (fun[fs] n : name => fun[fs] t : term => Var n = t) rx2 rx1.
Proof.
case/(pliftr2P fset0) => A [t [n [_ -> -> e]]].
by apply: (@pliftr2_intro _ _ fset0); [solve_supp|exact: fdisjoint0s|].
Qed.

(** Regression tests for the inference engine. *)

Section EngineRegressions.

Local Open Scope fset_scope.

(* An instance for a partial application is used, even though the function
   itself is not equivariant. *)
Variable g : bool -> name -> name.
Hypothesis g_true_eqvar : Equivariant (g true).
Existing Instance g_true_eqvar.

Lemma partial_app_eqvar : Equivariant (fun p : name * nat => g true p.1).
Proof. solve_equivariant. Qed.

(* [simpl_rename_eq] on a [match] whose scrutinee is not a variable, with
   leftover subgoals, used to fail with "Variable Ex should be bound to a
   term". *)
Variable h : name -> option name.

Lemma match_nonvar s (n : name) :
  rename s (match h n with Some m => m | None => n end) =
  match h (rename s n) with Some m => m | None => rename s n end.
Proof.
simpl_rename_eq.
all: admit.
Abort.

(* Functions between trivial types are trivial. *)
Lemma leq_rename s : rename s leq = leq.
Proof. solve_rename_eq. Qed.

Lemma renameKV_leaf s (n : name) : rename s (rename s^-1%fperm n) = n.
Proof. solve_rename_eq. Qed.

End EngineRegressions.

(** These used to take more than 10 seconds each, because [solve_supp] tried
    to unify unrelated sets of names. *)

Lemma names_domm_supp
    (s2 : {fmap string -> nat} * {fmap name * nat -> nat}) :
  supp (fun[fs] s' : {fmap string -> nat} * {fmap name * nat -> nat} =>
          names (domm s'.2) `#` names (domm s2.2)) (names s2).
Proof. solve_supp. Qed.

Lemma names_domm_snd (s : {fmap string -> nat} * {fmap name * nat -> nat}) :
  names (domm s.2) `<=` names s.
Proof. by apply/names_fsubsetP; solve_supp. Qed.

(** These need the support hypothesis [finsupp s `#` names (x, y)] to be split
    into [names x `|` names y] (cf. [simpl_names]), since [solve_fsubset]
    compares sets syntactically. *)

Definition pairu (s1 s2 : {fmap string -> nat} * {fmap name * nat -> nat}) :
    {fmap string -> nat} * {fmap name * nat -> nat} :=
  (unionm s1.1 s2.1, unionm s1.2 s2.2).

Instance pairu_eqvar : Equivariant pairu.
Proof. solve_equivariant. Qed.

Lemma names_pair_supp (h2 : {fmap name * nat -> nat}) :
  supp (fun[fs] s => pairu s (emptym, h2))
       (names ((emptym, h2) : {fmap string -> nat} * {fmap name * nat -> nat})).
Proof. solve_supp. Qed.

Lemma names_domm_pair (ls : {fmap string -> nat})
    (h1 : {fmap name * nat -> nat}) :
  names (domm h1) `<=` names (ls, h1).
Proof. by apply/names_fsubsetP; solve_supp. Qed.

(** Regression test: this injection used to take ~25 s, because the instances
    for [string] were declared with [#[hnf]], which made the renaming
    instances of [{fmap string -> _}] obtained through different paths
    expensive to compare. *)

Lemma inject_fun_fs (s2 : {fmap string -> nat} * {fmap name * nat -> nat})
    (rs : restr ({fmap string -> nat} * {fmap name * nat -> nat})) A s' :
  Some (mapr (fun[fs] s => pairu s s2) rs) = Some (Restr A s') ->
  mapr (fun[fs] s => pairu s s2) rs = Restr A s'.
Proof. by case. Qed.

(** Lemmas about [names] and restrictions. *)

Lemma namesm0_test : names (@emptym name nat) = fset0.
Proof. exact: namesm0. Qed.

Lemma allr_test (rx : restr term) (P : term -> Prop) :
  (forall t, P t) -> allr P rx.
Proof. by move=> H A t _; apply: H. Qed.

(** The rewriting pattern for [fun[fs]] recommended in [infer.v]. *)

Lemma mapr_unionm (m2 m : {fmap name -> nat}) A :
  names m2 `#` A ->
  mapr (fun[fs] m1 => unionm m1 m2) (Restr A m) = Restr A (unionm m m2).
Proof.
by move=> dis; rewrite (maprE (Af := names m2)); first by solve_supp.
Qed.

(** * Quotients and restriction over non-decidable nominal types *)

Section QuotientTests.

(** Finitely supported functions do not have computable names, but they
    still form a nominal type, and so do their restrictions. *)

Definition fs_restr := restr (name -[fs]-> bool).

Check (fs_restr : nominalType).

Lemma fs_Restr_rename (A : {fset name}) (f : name -[fs]-> bool) s :
  rename s (Restr A f) = Restr (rename s A) (rename s f).
Proof. exact: rename_Restr. Qed.

(** Hiding names that do not occur in the support does not change the
    value. *)

Lemma fs_Restr_fresh (f : name -[fs]-> bool) N A :
  supp f N -> N `#` A -> Restr A f = Restr fset0 f.
Proof.
move=> fs_f dis; apply/Restr_eqE; exists 1%fperm, N; split=> //=.
- by rewrite finsupp1 fdisjoint0s.
- move=> n nN; rewrite fperm1 in_fset0; apply/negbTE.
  by move: dis => /fdisjointP /(_ n nN).
by rewrite rename1.
Qed.

(** With decidable names, [restr] is ordered. *)

Check (restr nat : ordType).
Check (restr (name * name) : restrOrdType).

(** A quotient by a decidable relation inherits the order of the
    underlying type. *)

Definition mod2 (m n : nat) := odd m = odd n.

#[local] Instance mod2_equiv : Equivalence mod2.
Proof.
split; [by move=> ?|by move=> ??; exact: esym|by move=> ???; exact: etrans].
Qed.

Lemma mod2P m n : reflect (mod2 m n) (odd m == odd n).
Proof. exact: eqP. Qed.

Definition mod2K := qreprK mod2P.

Definition parity := quot mod2.

HB.instance Definition _ := Equality.copy parity (can_type mod2K).
HB.instance Definition _ := Choice.copy parity (can_type mod2K).
HB.instance Definition _ : hasOrd parity := CanHasOrd mod2K.

Lemma parity_eq m n : (Quot m == Quot n :> parity) = (odd m == odd n).
Proof. by apply/eqP/eqP => [/QuotE|e]; last apply/QuotE. Qed.

(** A nominal quotient: unordered pairs of names.  Declaring the relation
    canonical makes [quot upair_rel] a nominal type. *)

Definition upair_rel (p q : name * name) := p = q \/ p = (q.2, q.1).

#[local] Instance upair_rel_equiv : Equivalence upair_rel.
Proof.
split.
- by move=> p; left.
- by case=> [a b] [c d] [[-> ->]|[-> ->]]; [left|right].
case=> [a b] [c d] [e f] /=.
by case=> [[-> ->]|[-> ->]] [[-> ->]|[-> ->]]; [left|right|right|left].
Qed.

#[local] Instance upair_rel_eqvar : Equivariant upair_rel.
Proof.
by apply: eqvar_relI => s [a b] [c d] [[-> ->]|[-> ->]]; [left|right].
Qed.

Canonical upair_eqv := EqvarEquiv upair_rel.

Check (quot upair_rel : nominalType).

Lemma rename_upair s a b :
  rename s (Quot (a, b) : quot upair_rel) = Quot (rename s a, rename s b).
Proof. by rewrite rename_Quot. Qed.

Lemma upairC a b : Quot (a, b) = Quot (b, a) :> quot upair_rel.
Proof. by apply/QuotE; right. Qed.

(** Binding over a type without computable names: a finitely supported
    function under a binder. *)

Definition fs_abs_l (p : (name -[fs]-> bool) * name) := fset1 p.2.

Instance fs_abs_l_eqvar : Equivariant fs_abs_l.
Proof. rewrite /fs_abs_l; solve_equivariant. Qed.

Definition fs_abs := bound fs_abs_l.

Check (fs_abs : nominalType).

Lemma fs_abs_alpha (f : name -[fs]-> bool) N n n' :
  supp f N -> n' \notin N ->
  bind (f, n) = bind (rename (fperm2 n n') f, n') :> fs_abs.
Proof.
move=> fs_f n'N; apply/bindE.
exists (fperm2 n n'), (n |: N); split.
- move=> s dis; rewrite renamepE /= renamenE.
  rewrite (finsupp_fix dis) ?in_fset1U ?eqxx // fs_f //.
  apply: fdisjointSr dis; apply/fsubsetP => m mN.
  by rewrite in_fset1U mN orbT.
- rewrite finsupp_fperm2 /fs_abs_l /=; case: eqP => [_|_].
    exact: fdisjoint0s.
  apply/fdisjointP => m; rewrite in_fset2 in_fsetD in_fset1 in_fset1U.
  case/orP => /eqP ->; first by rewrite eqxx.
  by rewrite (negbTE n'N) orbF; case: (n' == n).
- by rewrite renamepE /= renamenE fperm2L.
Qed.

End QuotientTests.

(** Freshness, for arbitrary nominal types. *)

Section FreshTests.

Variable X : nominalType.

Lemma fresh_for_Restr1 (a : name) (x : X) : fresh_for a (Restr (fset1 a) x).
Proof. by apply/fresh_for_Restr; left; rewrite in_fset1. Qed.

Lemma fresh_for_pair_Some (a b : name) (x : X) :
  a != b -> fresh_for a x -> fresh_for a (b, Some x).
Proof.
move=> ab ax; apply/fresh_for_pair.
by split; [apply/fresh_for_name|apply/fresh_for_Some].
Qed.

End FreshTests.

(** Name abstraction, for decidable and arbitrary nominal types. *)

Section NameAbsTests.

Variable X : nominalType.

Check (name_abs X : nominalType).
Check (name_abs nat : decNominalOrdType).
Check (name_abs (name -[fs]-> bool) : nominalType).

Lemma Abs_name (a b : name) : Abs a a = Abs b b.
Proof.
have [->|ba] := eqVneq b a => //.
by apply/Abs_eqP; right; split; [apply/fresh_for_name|rewrite renamenE fperm2L].
Qed.

Lemma names_Abs_pair (a b : name) : a != b -> names (Abs a (a, b)) = fset1 b.
Proof.
move=> ab; rewrite names_Abs names_pair !namesnE fsetDUl fsetDv fset0U.
apply/eq_fset => n; rewrite in_fsetD !in_fset1.
by have [->|nb] := eqVneq n b; [rewrite eq_sym ab|rewrite andbF].
Qed.

Lemma conc_pair (a b : name) (x : X) (h : fresh_for b (Abs a (a, x))) :
  conc h = (b, rename (fperm2 a b) x).
Proof. by rewrite concE renamepE /= renamenE fperm2L. Qed.

Lemma name_abs_map_fst (a : name) (x : name * X) :
  name_abs_map (fun p : name * X => p.1) (Abs a x) = Abs a x.1.
Proof.
by rewrite name_abs_mapE //; apply: fresh_for_eqv; solve_equivariant.
Qed.

Lemma fresh_for_swap_Abs (a b c : name) (x : X) :
  fresh_for b x -> fresh_for c x ->
  rename (fperm2 b c) (Abs a x) = Abs a x.
Proof.
by move=> bx cx; apply: fresh_for_swap; apply/fresh_for_Abs; right.
Qed.

End NameAbsTests.
