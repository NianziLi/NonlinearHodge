import ComplexFiberBundle.Geometry.HodgeVariation.IsomonodromyClass


noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)

def horizontalMap : Coord (A.baseDimension r) →ₗ[ℝ] Coord C.D.dim :=
  k.E.symm.toLinearMap.comp (LinearMap.inl ℝ _ _)

theorem horizontalMap_spec (μ : Coord (A.baseDimension r)) :
    k.E (k.horizontalMap μ) = (μ,0) := k.E.apply_symm_apply _

def arc (R : Coord C.D.dim → Coord C.D.dim) (μ : Coord (A.baseDimension r))
    (t : ℝ) := R (a.val + t • k.horizontalMap μ)

theorem arc_derivative {R : Coord C.D.dim → Coord C.D.dim} (h : k.Retracts R)
    (μ : Coord (A.baseDimension r)) :
    k.arc R μ 0 = a.val ∧ ContDiffAt ℝ ∞ (k.arc R μ) 0 ∧
      HasDerivAt (k.arc R μ) (k.horizontalMap μ) 0 := by
  let g := fun t : ℝ => a.val + t • k.horizontalMap μ
  have g₀ : g 0 = a.val := by simp [g]
  have hd : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hg : HasDerivAt g (k.horizontalMap μ) 0 := by
    simpa [g] using ((hasDerivAt_id' (0 : ℝ)).smul_const (k.horizontalMap μ)).const_add a.val
  have hr : ContDiffAt ℝ ∞ R (g 0) := by rw [g₀]; exact h.2.1
  have e : fderiv ℝ R (g 0) (k.horizontalMap μ) = k.horizontalMap μ := by
    apply k.E.injective
    rw [g₀,k.retract_derivative h,k.horizontalMap_spec]
  exact ⟨(congrArg R g₀).trans h.1,hr.comp _ hd.contDiffAt,
    e ▸ (hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg⟩

theorem arc_constant {R : Coord C.D.dim → Coord C.D.dim} (h : k.Retracts R)
    (hs : SmoothInCharts H plots)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hM : (H (C.c a)).val.val.1 ∈ M.domain)
    (μ : Coord (A.baseDimension r)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (v : C.D.Pts) (hv : (H (C.c v)).val.val.1 ∈ M.domain),
      v.val = k.arc R μ t ∧ markedClass M (H (C.c v)).val hv = markedClass M (H (C.c a)).val hM := by
  have ht : Tendsto (fun t : ℝ => a.val + t • k.horizontalMap μ) (𝓝 0) (𝓝 a.val) := by
    have h₀ : Continuous (fun t : ℝ => a.val + t • k.horizontalMap μ) := by fun_prop
    simpa using h₀.tendsto 0
  filter_upwards [ht.eventually (k.retracts_fixed M h hs genus hM)] with t ht
  obtain ⟨_,v,hv,_,ev,_,eq⟩ := ht
  exact ⟨v,hv,ev,eq⟩

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
