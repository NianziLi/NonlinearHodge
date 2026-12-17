import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalModelEquivalence
import ComplexFiberBundle.Geometry.HodgeVariation.ReindexPrincipalAtlas

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E P S G ι κ η M L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    {A : Atlas P E S G ι} {D : Charts S M κ} {H : Charts G L η}

namespace BundleTypes.Model

universe u v w

/-- Every smooth principal model is represented on the fixed product
chart space with any prescribed family of indices surjecting onto the
base, paired with the group for right translation. -/
theorem standardRepresentative {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} [Nonempty S]
    (P : Model.{u,v,w} D H) {T : Type*} (τ : T → S) (hτ : Function.Surjective τ) :
    ∃ Q : SmoothModel.{u} ((Fin 2 → ℝ) × Z) (T × G) D H, SmoothIsom P.A Q.A := by
  obtain ⟨e⟩ := P.pr.modelEquiv
  obtain ⟨a,ha⟩ := Rechart.covering P.A τ hτ
  exact ⟨{Total := P.Total, A := Rechart.atlas P.pr e a ha,
          pr := Rechart.principal P.pr e a ha},
    Rechart.isom P.pr e a ha⟩

end BundleTypes.Model

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
