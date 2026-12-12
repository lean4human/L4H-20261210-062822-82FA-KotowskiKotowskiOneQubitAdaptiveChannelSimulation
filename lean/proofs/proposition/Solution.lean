-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.QuantumChannels.OneQubitAdaptiveSimulationRefutation

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder
open OneQubitSimulation
open D5.S3.Quantum.QuantumChannels
open D5.S3.Quantum.Foundation.FiniteKrausChannel

private def upstreamMeasurement {d k : ℕ} (P : Measurement d k) :
    OneQubitAdaptiveSimulationRefutation.Measurement (Fin d) k where
  projector := P.projector
  record := ⟨P.selfAdjoint, P.idempotent, P.orthogonal, P.complete⟩

private def upstreamTree {d : ℕ} :
    {R : ℕ} → Protocol d R → OneQubitAdaptiveSimulationRefutation.Protocol (Fin d) R
  | _, .leaf success => .leaf success
  | _, .node k U P child =>
      .node k U (upstreamMeasurement P) (fun o => upstreamTree (child o))

private theorem upstreamKrausAtNode {d R k : ℕ}
    (U : unitary (Workspace d)) (P : OneQubitAdaptiveSimulationRefutation.Measurement (Fin d) k)
    (child : Fin k → OneQubitAdaptiveSimulationRefutation.Protocol (Fin d) R)
    (B : Workspace d) (o : Fin k) (h : (child o).History) (a : Fin 2) :
    (OneQubitAdaptiveSimulationRefutation.Protocol.node k U P child).krausFrom B ⟨o, h⟩ a =
      (child o).krausFrom (P.projector o * (U : Workspace d) * B) h a := by
  unfold OneQubitAdaptiveSimulationRefutation.Protocol.krausFrom
  change (if (child o).succeeds h then _ else _) =
    (if (child o).succeeds h then _ else _)
  split
  · change (CStarMatrix.ofMatrix.symm
        ((child o).branch h * P.projector o * (U : Workspace d) * B)).submatrix _ _ = _
    rw [mul_assoc, mul_assoc, mul_assoc]
  · rfl

private theorem upstreamHistorySum {d R : ℕ} (t : Protocol d R)
    (B : Workspace d) (X : SystemMatrix d) :
    (∑ h : (upstreamTree t).History, ∑ a : Fin 2,
      (upstreamTree t).krausFrom B h a * X * ((upstreamTree t).krausFrom B h a).conjTranspose) =
        t.successfulMapFrom B X := by
  induction t generalizing B with
  | leaf success =>
      change (∑ h : Unit, _) = _
      rw [Fintype.sum_unique]
      cases success with
      | false =>
          change (∑ _a : Fin 2, (0 : SystemMatrix d) * X *
            (0 : SystemMatrix d).conjTranspose) = 0
          simp only [zero_mul, Finset.sum_const_zero]
      | true =>
          change (∑ a : Fin 2,
            Protocol.kraus (1 * B) a * X * (Protocol.kraus (1 * B) a).conjTranspose) =
              ∑ a : Fin 2, Protocol.kraus B a * X * (Protocol.kraus B a).conjTranspose
          simp only [one_mul]
  | node k U P child ih =>
      change (∑ h : (o : Fin k) × (upstreamTree (child o)).History, ∑ a : Fin 2,
        (OneQubitAdaptiveSimulationRefutation.Protocol.node k U (upstreamMeasurement P)
          (fun o => upstreamTree (child o))).krausFrom B h a * X *
            ((OneQubitAdaptiveSimulationRefutation.Protocol.node k U (upstreamMeasurement P)
              (fun o => upstreamTree (child o))).krausFrom B h a).conjTranspose) =
        ∑ o : Fin k, (child o).successfulMapFrom (P.projector o * (U : Workspace d) * B) X
      rw [Fintype.sum_sigma]
      simp only [upstreamKrausAtNode, upstreamMeasurement]
      exact Finset.sum_congr rfl (fun o _ => ih o (P.projector o * (U : Workspace d) * B))

private theorem upstreamTreeMap {d R : ℕ} (t : Protocol d R) (X : SystemMatrix d) :
    (upstreamTree t).successfulMap X = t.successfulMapFrom 1 X := by
  simpa only [OneQubitAdaptiveSimulationRefutation.Protocol.successfulMap,
    PhyslibLeaf.MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type] using upstreamHistorySum t 1 X

private def upstreamProtocol {d R : ℕ} (p : RandomizedProtocol d R) :
    OneQubitAdaptiveSimulationRefutation.RandomizedProtocol (Fin d) R where
  seeds := p.seeds
  probability := p.probability
  tree s := upstreamTree (p.tree s)

private theorem upstreamMixtureMap {d R : ℕ} (p : RandomizedProtocol d R)
    (X : SystemMatrix d) : (upstreamProtocol p).mixtureMap X = p.mixtureMap X := by
  simp only [OneQubitAdaptiveSimulationRefutation.RandomizedProtocol.mixtureMap,
    RandomizedProtocol.mixtureMap, upstreamProtocol, upstreamTreeMap]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply OneQubitAdaptiveSimulationRefutation.result
  obtain ⟨R, q₀, hq₀, simulate⟩ := h
  refine ⟨R, q₀, hq₀, ?_⟩
  intro d Φ
  obtain ⟨p, q, hq, hp⟩ := simulate d ⟨Φ.toCompletelyPositiveMap, Φ.trace_preserving⟩
  exact ⟨upstreamProtocol p, q, hq, fun X => (upstreamMixtureMap p X).trans (hp X)⟩
