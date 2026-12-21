import NonlinearBKNMorphism.Algebra.LieTheory.TorusExponential

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Associated bundles,
Definition 2.34, source line 1051. This is the connected-center step for
the finite central covering argument.

The Lie algebra is represented in the identity chart by velocities of
curves. Its center is the kernel of the differential of Ad. The real
circle is the subgroup of complex units of absolute value one.
Smoothness in both directions is expressed by smooth local extensions
in translated identity charts, using the embedded subgroup in K and the
standard embedding of the product of circles into complex coordinate
space. The coordinate exponential has factor 2πi.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups
open RealCenter

namespace RealCenter.Frame

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Frame K E)
  {r : ℕ} {A : Subgroup K}

/-- Smooth local extensions of the forward map in translated charts.
Both the coordinate value and its inverse-chart equality are recorded. -/
def SmoothFromTorus (f : Torus r → A) : Prop :=
  ∀ z : Torus r, ∃ F : (Fin r → ℂ) → E, F 1 = 0 ∧ ContDiffAt ℝ ∞ F 1 ∧
    ∀ᶠ w in 𝓝 (1 : Torus r),
      (f z : K)⁻¹ * (f (z*w) : K) = C.pt (F (values w)) ∧
      C.read ((f z : K)⁻¹ * (f (z*w) : K)) = F (values w)

/-- Smooth local extensions of the inverse in the ambient chart of K. -/
def SmoothToTorus (f : A → Torus r) : Prop :=
  ∀ a : A, ∃ F : E → (Fin r → ℂ), ContDiffAt ℝ ∞ F 0 ∧
    ∀ᶠ b in 𝓝 (1 : A), values ((f a)⁻¹ * f (a*b)) = F (C.read b.val)

variable [FiniteDimensional ℝ E] [ConnectedSpace K] [T2Space K] [CompactSpace K]

private theorem buildCoordinates :
    ∃ (L : (Fin (Module.finrank ℝ C.center) → ℝ) ≃ₗ[ℝ] C.center)
      (θ : Torus (Module.finrank ℝ C.center) ≃* C.imageGroup),
      L '' integerPoints (Module.finrank ℝ C.center) = {v : C.center | C.zExp v = 1} ∧
      (∀ t, (θ (torusExp t) : K) = C.zExp (L t)) ∧
      C.SmoothFromTorus θ ∧ C.SmoothToTorus θ.symm := by
  let n := Module.finrank ℝ C.center
  obtain ⟨L,hL⟩ := C.periodBasis
  obtain ⟨hj,ha,_⟩ := C.centralParam
  obtain ⟨l,l0,sl,_,hl⟩ := C.logarithm
  let f : (Fin n → ℝ) → C.imageGroup := fun t => ⟨C.zExp (L t),⟨L t,rfl⟩⟩
  have f0 : f 0 = 1 := by
    apply Subtype.ext
    change C.zExp (L 0) = 1
    rw [map_zero,hj.zero]
  have fa (t s : Fin n → ℝ) : f (t+s) = f t * f s := by
    apply Subtype.ext
    change C.zExp (L (t+s)) = C.zExp (L t) * C.zExp (L s)
    rw [map_add,ha]
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨v,hv⟩ := y.property
    refine ⟨L.symm v,Subtype.ext ?_⟩
    change C.zExp (L (L.symm v)) = y.val
    rwa [L.apply_symm_apply]
  have fk (t : Fin n → ℝ) : f t = 1 ↔ t ∈ integerPoints n := by
    rw [← hL]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  obtain ⟨θ,hθ⟩ := torusDescent f f0 fa fs fk
  have formula (t : Fin n → ℝ) : (θ (torusExp t) : K) = C.zExp (L t) :=
    congrArg Subtype.val (hθ t)
  refine ⟨L,θ,?_,formula,?_,?_⟩
  · ext v
    constructor
    · rintro ⟨t,ht,rfl⟩; exact (hL t).mpr ht
    · intro hv
      refine ⟨L.symm v,(hL _).mp ?_,L.apply_symm_apply v⟩
      rw [L.apply_symm_apply]; exact hv
  · intro z
    let T (x : Fin n → ℂ) := L (turns x)
    have t0 : T 1 = 0 := by simp only [T,turns_one,map_zero]
    have st : ContDiffAt ℝ ∞ T 1 :=
      L.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp 1 smooth_turns
    let U (x : Fin n → ℂ) := C.read (C.zExp (T x))
    have u0 : U 1 = 0 := by simp only [U,t0,hj.zero,C.read_one]
    have su : ContDiffAt ℝ ∞ U 1 := by
      have h : ContDiffAt ℝ ∞ (fun x => C.read (C.zExp x)) (T 1) := by
        rw [t0]; exact hj.smooth
      exact h.comp 1 st
    have tt : Tendsto T (𝓝 1) (𝓝 0) := by simpa only [t0] using st.continuousAt.tendsto
    have tv : Tendsto (values (r := n)) (𝓝 1) (𝓝 1) := continuous_values.tendsto 1
    have te := hj.tend.comp (tt.comp tv)
    refine ⟨U,u0,su,?_⟩
    filter_upwards [te.eventually C.pt_read] with w hw
    have hw' : (θ w : K) = C.zExp (T (values w)) := by
      simpa only [torusExp_turns] using formula (turns (values w))
    rw [map_mul]
    change (θ z : K)⁻¹ * ((θ z : K) * (θ w : K)) = C.pt (U (values w)) ∧
      C.read ((θ z : K)⁻¹ * ((θ z : K) * (θ w : K))) = U (values w)
    rw [inv_mul_cancel_left,hw']
    exact ⟨hw.symm,rfl⟩
  · intro a
    let U (x : E) := values (torusExp (L.symm (l x)))
    have su : ContDiffAt ℝ ∞ U 0 := by
      have h : ContDiffAt ℝ ∞ (fun x => L.symm (l x)) 0 :=
        L.symm.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp 0 sl
      exact smooth_torusExp.contDiffAt.comp 0 h
    refine ⟨U,su,?_⟩
    have tv : Tendsto (fun b : C.imageGroup => b.val) (𝓝 1) (𝓝 1) :=
      continuous_subtype_val.tendsto 1
    filter_upwards [tv.eventually hl] with b hb
    have he : θ (torusExp (L.symm (l (C.read b.val)))) = b := by
      apply Subtype.ext
      rw [formula,L.apply_symm_apply]
      exact hb (C.imageCentral b.property)
    have he' := congrArg θ.symm he
    rw [θ.symm_apply_apply] at he'
    rw [map_mul,inv_mul_cancel_left]
    exact congrArg values he'.symm

end RealCenter.Frame

/-- Exponential lattice and smooth torus coordinates of the connected
center of a compact connected real Lie group, in arbitrary finite
-dimensional real manifold coordinates. -/
theorem connectedCenterExponentialLattice (E K : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [ConnectedSpace K] [ChartedSpace E K]
    [IsManifold 𝓘(ℝ,E) ∞ K] [LieGroup 𝓘(ℝ,E) ∞ K] :
    let C := realFrame E K
    let r := Module.finrank ℝ C.center
    C.velocities (connectedCenter K) = (C.center : Set E) ∧
    (∀ v : E, C.Line v (fun t : ℝ => C.exponential (t • v))) ∧
    ∃ (A : Subgroup K) (L : (Fin r → ℝ) ≃ₗ[ℝ] C.center) (θ : Torus r ≃* A),
      (A : Set K) = connectedCenter K ∧
      L '' integerPoints r = {v : C.center | C.exponential v.val = 1} ∧
      (∀ t, (θ (torusExp t) : K) = C.exponential (L t).val) ∧
      C.SmoothFromTorus θ ∧ C.SmoothToTorus θ.symm := by
  let C := realFrame E K
  obtain ⟨L,θ,hker,hformula,hforward,hbackward⟩ := C.buildCoordinates
  exact ⟨C.velocities_eq,C.exponential_line,C.imageGroup,L,θ,C.imageEq.1,
    hker,hformula,hforward,hbackward⟩

end ComplexFiberBundle.Algebra.LieGroups
end