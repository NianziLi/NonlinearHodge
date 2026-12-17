import ComplexFiberBundle.Geometry.HodgeVariation.OpenProjectiveFamily

noncomputable section
open Filter Topology Set
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {f : Y → S}
  (A : SmoothProjectiveCurves f)

private theorem dim_le (s t x : S)
    (hs : x ∈ (A.localChart s).e.source) (ht : x ∈ (A.localChart t).e.source) :
    A.baseDimension s ≤ A.baseDimension t := by
  let e := (A.localChart s).e
  let r := (A.localChart t).e
  let g := r ∘ e.symm
  let h := e ∘ r.symm
  have dg : DifferentiableAt ℂ g (e x) :=
    Common.base_change A s t (e.map_source hs) (by rw [show (A.localChart s).e.symm (e x) = x from e.left_inv hs];exact ht)
  have dh : DifferentiableAt ℂ h (g (e x)) := by
    rw [show g (e x) = r x from congrArg r (e.left_inv hs)]
    exact Common.base_change A t s (r.map_source ht)
      (by rw [show (A.localChart t).e.symm (r x) = x from r.left_inv ht]; exact hs)
  have he : h ∘ g =ᶠ[𝓝 (e x)] id := by
    have hr : e.symm (e x) ∈ r.source := by rw [e.left_inv hs];exact ht
    filter_upwards [e.open_target.mem_nhds (e.map_source hs),
      (e.symm.continuousAt (e.map_source hs)).preimage_mem_nhds (r.open_source.mem_nhds hr)]
      with z hz hrz
    change e (r.symm (r (e.symm z))) = z
    rw [r.left_inv hrz,e.right_inv hz]
  have inj : Function.Injective (fderiv ℂ g (e x)).toLinearMap := by
    apply Function.LeftInverse.injective (g := fderiv ℂ h (g (e x)))
    intro v
    exact DFunLike.congr_fun (((fderiv_comp (e x) dh dg).symm.trans he.fderiv_eq).trans fderiv_id) v
  simpa only [Base,finrank_euclideanSpace_fin] using
    LinearMap.finrank_le_finrank_of_injective inj

/-- Chart dimensions agree over an overlap by the inverse differentiated
coordinate changes. In particular, a whole base chart lies in one stratum. -/
theorem baseDimension_const_on_chart (s : S) {t : S}
    (ht : t ∈ (A.localChart s).e.source) : A.baseDimension t = A.baseDimension s :=
  le_antisymm (dim_le A t s t (A.localChart t).mem ht) (dim_le A s t t ht (A.localChart t).mem)

theorem baseDimension_locallyConstant : IsLocallyConstant A.baseDimension := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
  filter_upwards [(A.localChart s).e.open_source.mem_nhds (A.localChart s).mem] with t ht
  exact baseDimension_const_on_chart A s ht

theorem constant_dimension [PreconnectedSpace S] (s : S) :
    ∀ t, A.baseDimension t = A.baseDimension s :=
  fun t => (baseDimension_locallyConstant A).apply_eq_of_preconnectedSpace t s

def stratum (d : ℕ) : Set S := {s | A.baseDimension s = d}

theorem stratum_clopen (d : ℕ) : IsClopen (stratum A d) :=
  (show IsClopen ({d} : Set ℕ) from ⟨isClosed_discrete _,isOpen_discrete _⟩).preimage
    (baseDimension_locallyConstant A).continuous

theorem total_clopen (d : ℕ) : IsClopen (f ⁻¹' stratum A d) :=
  (stratum_clopen A d).preimage A.continuous

abbrev stratumProjection (d : ℕ) := openProjection f (stratum A d)

theorem continuous_stratumProjection (d : ℕ) : Continuous (stratumProjection A d) :=
  (A.continuous.comp continuous_subtype_val).subtype_mk _

variable (hn : ∀ t, Nonempty (CurveFiber f t))

def stratumFamily (d : ℕ) : SmoothProjectiveCurves (stratumProjection A d) :=
  openFamily A hn (stratum A d) (stratum_clopen A d).isOpen

theorem stratum_dimension (d : ℕ) :
    ∀ s, (stratumFamily A hn d).baseDimension s = d := fun s => s.property

abbrev stratumFiber {d : ℕ} (s : ↥(stratum A d)) :=
  openFiber f (stratum A d) s

include hn in
theorem stratum_nonempty (d : ℕ) :
    ∀ s, Nonempty (CurveFiber (stratumProjection A d) s) :=
  open_nonempty f hn (stratum A d)

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
