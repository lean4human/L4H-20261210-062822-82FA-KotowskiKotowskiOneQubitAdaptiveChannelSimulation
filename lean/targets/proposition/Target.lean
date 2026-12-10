import Mathlib

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder

abbrev OneQubitSimulation.SystemMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev OneQubitSimulation.Workspace (d : ℕ) :=
  CStarMatrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ

/-- Complex-linear, completely positive, trace-preserving maps on the system. -/
structure OneQubitSimulation.Channel (d : ℕ) where
  toCompletelyPositiveMap :
    CompletelyPositiveMap (CStarMatrix (Fin d) (Fin d) ℂ) (CStarMatrix (Fin d) (Fin d) ℂ)
  trace_preserving : ∀ X : CStarMatrix (Fin d) (Fin d) ℂ,
    Matrix.trace (toCompletelyPositiveMap X) = Matrix.trace X

open OneQubitSimulation

/-- A finite complete family of orthogonal projections on the system and its qubit. -/
structure OneQubitSimulation.Measurement (d k : ℕ) where
  projector : Fin k → Workspace d
  selfAdjoint : ∀ o,
    star (CStarMatrix.ofMatrix.symm (projector o)) = CStarMatrix.ofMatrix.symm (projector o)
  idempotent : ∀ o,
    CStarMatrix.ofMatrix.symm (projector o) * CStarMatrix.ofMatrix.symm (projector o) =
      CStarMatrix.ofMatrix.symm (projector o)
  orthogonal : ∀ o p, o ≠ p →
    CStarMatrix.ofMatrix.symm (projector o) * CStarMatrix.ofMatrix.symm (projector p) = 0
  complete : ∑ o, CStarMatrix.ofMatrix.symm (projector o) = 1

/-- Each node applies a unitary and then measures. Leaves carry success flags. -/
inductive OneQubitSimulation.Protocol (d : ℕ) : ℕ → Type
  | leaf {R : ℕ} (success : Bool) : OneQubitSimulation.Protocol d R
  | node {R : ℕ} (k : ℕ) (U : unitary (Workspace d))
      (P : Measurement d k) (child : Fin k → OneQubitSimulation.Protocol d R) :
      OneQubitSimulation.Protocol d (R + 1)

/-- Compression from the initial qubit basis state to a final qubit basis vector. -/
noncomputable def OneQubitSimulation.Protocol.kraus {d : ℕ}
    (B : Workspace d) (a : Fin 2) : SystemMatrix d :=
  (CStarMatrix.ofMatrix.symm B).submatrix (fun i => (i, a)) (fun j => (j, 0))

/-- The sum of the successful contributions, given the preceding branch product. -/
noncomputable def OneQubitSimulation.Protocol.successfulMapFrom {d : ℕ} :
    {R : ℕ} → Protocol d R → Workspace d → SystemMatrix d → SystemMatrix d
  | _, .leaf false, _, _ => 0
  | _, .leaf true, B, X =>
      ∑ a : Fin 2, Protocol.kraus B a * X * (Protocol.kraus B a).conjTranspose
  | _, .node k U P child, B, X =>
      ∑ o : Fin k, successfulMapFrom (child o) (P.projector o * (U : Workspace d) * B) X

structure OneQubitSimulation.RandomizedProtocol (d R : ℕ) where
  seeds : ℕ
  probability : Convexity.StdSimplex ℝ (Fin seeds)
  tree : Fin seeds → Protocol d R

noncomputable def OneQubitSimulation.RandomizedProtocol.mixtureMap {d R : ℕ}
    (p : RandomizedProtocol d R) (X : SystemMatrix d) : SystemMatrix d :=
  ∑ s, (p.probability.weights s : ℂ) • (p.tree s).successfulMapFrom 1 X

def wishpool_target_prop : Prop :=
  ∃ R₀ : ℕ, ∃ q₀ : ℝ, 0 < q₀ ∧
    ∀ d : ℕ, ∀ Φ : Channel d, ∃ p : RandomizedProtocol d R₀, ∃ q : ℝ,
      q₀ ≤ q ∧
        ∀ X : SystemMatrix d,
          p.mixtureMap X = (q : ℂ) •
            CStarMatrix.ofMatrix.symm (Φ.toCompletelyPositiveMap (CStarMatrix.ofMatrix X))
