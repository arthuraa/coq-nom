(** Main entry point of the library: exports the nominal structures, their
    instances, the support inference machinery, name abstraction, name
    restriction and the derivation of nominal instances for inductive
    types. *)

From nominal Require Export
  axioms name structures quotient bound name_abs restr deriving.
From nominal.instances Require Export
  trivial name function prod option seq sum fsfun fset fmap mem sub transfer.
From nominal.support Require Export basic function infer more fresh.
