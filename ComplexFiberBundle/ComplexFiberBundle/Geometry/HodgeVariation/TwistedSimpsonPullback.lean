import ComplexFiberBundle.Geometry.HodgeVariation.VerticalIsomorphism

noncomputable section

open Filter
open scoped Topology Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
universe u

variable {S T : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {J : HiggsMorphisms.Object T} {x : D.total.carrier} {y : J.total.carrier}

namespace VerticalChange

theorem reference (D : HiggsMorphisms.Object S) (x : D.total.carrier) :
    Nonempty (NativeLift D x) := by
  let p := TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective
    p (LinearMap.range_eq_top.mpr (D.submersive x))
  exact ⟨s.restrictScalars ℝ,fun v => LinearMap.congr_fun hs v⟩

variable (c : VerticalChange D x J y)

/-- The energy horizontal lift is preserved. On the pullback the
Levi form is evaluated on the two images. It is enough to know
nondegeneracy in the original vertical directions. -/
theorem energy_orthogonal_iff
    (Ω : J.total.model →ₗ[ℝ] (NativeVertical J y →ₗ[ℝ] ℝ))
    (hΩ : ∀ v : NativeVertical J y, (∀ w, Ω v.val w = 0) → v = 0)
    (τ : NativeLift J y) (ht : ∀ (b : T.model) w, Ω (τ.val b) w = 0)
    (σ s : NativeLift D x) :
    (∀ (μ : S.model) v, Ω (c.total (s.val μ)) (c.vert v) = 0) ↔ s = c.lift σ τ := by
  constructor
  · intro hs
    apply c.lift_unique
    intro μ
    have hz : c.displacement s τ μ = 0 := by
      apply hΩ
      intro w
      obtain ⟨v,rfl⟩ := c.vert.surjective w
      change Ω ((show J.total.model from τ.val (c.base μ)) - c.total (s.val μ)) (c.vert v) = 0
      erw [map_sub,LinearMap.sub_apply,ht,hs,sub_zero]
    exact (sub_eq_zero.mp (congrArg Subtype.val hz)).symm
  · rintro rfl μ v
    erw [c.lift_eq,ht]

/-- Characterization by the two pullback lifts and the restricted
quaternionic Hermitian structure. -/
structure Matches (r : NativeReconstruction J y) (s : NativeReconstruction D x) : Prop where
  gm : ∀ μ : S.model, c.total (s.gm.val μ) = r.gm.val (c.base μ)
  symplectic : ∀ μ : S.model, c.total (s.symplectic.val μ) = r.symplectic.val (c.base μ)
  A : ∀ v, c.vert (s.A v) = r.A (c.vert v)
  B : ∀ v, c.vert (s.B v) = r.B (c.vert v)
  metric : ∀ v w, s.metric v w = r.metric (c.vert v) (c.vert w)

theorem pull_match (σ : NativeLift D x) (r : NativeReconstruction J y) :
    c.Matches r (c.pull σ r) :=
  ⟨c.lift_eq σ r.gm,c.lift_eq σ r.symplectic,c.vertA σ r,c.vertB σ r,fun _ _ => rfl⟩

theorem unique_match (σ : NativeLift D x) (r : NativeReconstruction J y)
    (s : NativeReconstruction D x) (hs : c.Matches r s) : s = c.pull σ r := by
  have hg := c.lift_unique σ _ _ hs.gm
  have he := c.lift_unique σ _ _ hs.symplectic
  have ha : s.A = c.pullEnd r.A := LinearMap.ext fun v =>
    c.vert.injective ((hs.A v).trans (c.vertA σ r v).symm)
  have hb : s.B = c.pullEnd r.B := LinearMap.ext fun v =>
    c.vert.injective ((hs.B v).trans (c.vertB σ r v).symm)
  have hm := funext fun v => funext (hs.metric v)
  unfold pull
  rw [← hg,← he,← ha,← hb,← hm]

/-- Theorem 6.32, the base change step. This constructs the unique
reconstruction for a holomorphic fiberwise comparison from the joint
equations. The identification of the comparison, KS field and joint
equations on the actual relative moduli is a separate geometric step. -/
theorem twistedSimpsonPullback
    {φ : ComplexManifold.HolomorphicMap S T}
    {H : ComplexManifold.HolomorphicMap D.total J.total}
    (cover : CoveredBy D J φ H) (hi : FiberInverse cover x)
    (hθ : ∀ μ : S.model, holDerivative H x (D.theta x μ) =
      J.theta (H x) (holDerivative φ (D.projection x) μ))
    (r : NativeReconstruction J (H x))
    (hk : IsHyperkahlerTangent J (H x) r.A r.B r.metric)
    (hb : ∀ v, r.B v = Complex.I • v) (hj : r.JointEquations) :
    let d := ofFiberInverse cover hi
    (∃! s, d.Matches r s) ∧
    ∀ s, d.Matches r s → s.Laws ∧ ∀ v,
      d.vert (HitchinTwist.twist s.A s.B v) = HitchinTwist.twist r.A r.B (d.vert v) := by
  let d := ofFiberInverse cover hi
  obtain ⟨σ⟩ := reference D x
  refine ⟨⟨d.pull σ r,d.pull_match σ r,d.unique_match σ r⟩,?_⟩
  intro s hs
  rw [d.unique_match σ r s hs]
  exact ⟨d.pull_laws σ r ((r.laws_iff_joint hk hb).mpr hj) hθ,d.vertTwist σ r⟩

end VerticalChange
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end