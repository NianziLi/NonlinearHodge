import NonlinearBKNMorphism.Geometry.Correspondence.SmoothChartJ
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-!
# Projection charts with complex-linear differentials

Complete the surjection in complex coordinates using a complex-linear
projection onto its kernel. The real inverse function theorem gives a
smooth chart with these last coordinates and the prescribed projection
as first coordinates. Its derivative preserves multiplication by i
throughout the chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Bochner.MetricTensor Bochner.FiberBlocks NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology

variable {B W : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

local instance projectionBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance projectionFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

private theorem complete_complex_derivative (L : (B × W) →L[ℝ] B)
    (lin : ∀ v, L (Complex.I • v) = Complex.I • L v) (surj : Function.Surjective L) :
    ∃ R : (B × W) →L[ℂ] W, (L.prod (R.restrictScalars ℝ)).IsInvertible := by
  let A : (B × W) →ₗ[ℂ] B := {
    toFun := L
    map_add' := map_add L
    map_smul' := fun c v => by
      change L (c • v) = c • L v
      rw [complex_smul_split c v, complex_smul_split c (L v),map_add,map_smul,map_smul,lin] }
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr surj
  obtain ⟨s,hs⟩ := A.exists_rightInverse_of_surjective hA
  have hd : Module.finrank ℂ A.ker = Module.finrank ℂ W := by
    have h := A.finrank_range_add_finrank_ker
    rw [hA,finrank_top,Module.finrank_prod] at h
    exact Nat.add_left_cancel h
  let e := LinearEquiv.ofFinrankEq _ _ hd
  let P : (B × W) →ₗ[ℂ] A.ker := (LinearMap.id - s.comp A).codRestrict _ fun v => by
    change A (v - s (A v)) = 0
    rw [map_sub,show A (s (A v)) = A v from DFunLike.congr_fun hs (A v),sub_self]
  let R := (e.toLinearMap.comp P).toContinuousLinearMap
  let M := (L.prod (R.restrictScalars ℝ)).toLinearMap
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h₁ : A v = 0 := congrArg Prod.fst hv
    have h₂ : e (P v) = 0 := congrArg Prod.snd hv
    have h₃ : P v = 0 := e.injective (h₂.trans e.map_zero.symm)
    have h₄ : v - s (A v) = 0 := congrArg Subtype.val h₃
    simpa [h₁] using h₄
  let E := LinearEquiv.ofBijective M ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨R,E.toContinuousLinearEquiv,rfl⟩

private theorem complex_projection_coordinates {r : (B × W) → B} {z : B × W}
    {good : (B × W) → Prop}
    (h : ∀ᶠ y in 𝓝 z, good y ∧ ContDiffAt ℝ ∞ r y)
    (lin : ∀ v, fderiv ℝ r z (Complex.I • v) = Complex.I • fderiv ℝ r z v)
    (surj : Function.Surjective (fderiv ℝ r z)) :
    ∃ (e : OpenPartialHomeomorph (B × W) (B × W)) (R : (B × W) →L[ℂ] W),
      z ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y ∈ e.source, good y ∧ ContDiffAt ℝ ∞ r y) ∧
      ⇑e = fun y => (r y,R y) := by
  let _ := FiniteDimensional.completeSpace ℝ (B × W)
  obtain ⟨R,E,eq⟩ := complete_complex_derivative _ lin surj
  let L := R.restrictScalars ℝ
  let k (y : B × W) := (r y,L y)
  have hk : ContDiffAt ℝ ∞ k z := h.self_of_nhds.2.prodMk L.contDiff.contDiffAt
  have hd : HasFDerivAt k E.toContinuousLinearMap z := by
    rw [eq]
    exact (h.self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt.prodMk L.hasFDerivAt
  have hi : (fderiv ℝ k z).IsInvertible := ⟨E,hd.fderiv.symm⟩
  obtain ⟨U,hU,oU,hz⟩ := eventually_nhds_iff.mp
    (h.and ((hk.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds))
  let c := hk.toOpenPartialHomeomorph k hd (by simp)
  let e := c.restrOpen U oU
  have regular (y : B × W) (hy : y ∈ e.source) : ContDiffAt ℝ ∞ e y :=
    (hU y hy.2).1.2.prodMk L.contDiff.contDiffAt
  refine ⟨e,R,⟨hk.mem_toOpenPartialHomeomorph_source hd (by simp),hz⟩,
    fun y hy => (regular y hy).contDiffWithinAt,?_,fun y hy => (hU y hy.2).1,rfl⟩
  intro a ha
  have hy := e.map_target ha
  have he := regular _ hy
  obtain ⟨E',hE'⟩ := (hU (e.symm a) hy.2).2
  have hd' : HasFDerivAt e E'.toContinuousLinearMap (e.symm a) := by
    rw [hE']
    exact (he.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm ha hd' he).contDiffWithinAt

variable {T S : Type*} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [IsManifold 𝓘(ℂ,B × W) 1 T] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] {f : T → S}

local instance projectionSourceReal : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance projectionBaseReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- A real-smooth submersion with complex-linear differential admits
local projection coordinates compatible with the complex structures. -/
theorem complex_submersion_chart
    (hf : ContMDiff 𝓘(ℝ,B × W) 𝓘(ℝ,B) ∞ f)
    (linear : ∀ x v, D (B × W) B f x (Complex.I • v) = Complex.I • D (B × W) B f x v)
    (onto : ∀ x, Function.Surjective (D (B × W) B f x)) (x : T) :
    ∃ c : OpenPartialHomeomorph T (B × W), x ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ c.symm c.target ∧
      (∀ t ∈ c.source, f t ∈ (chartAt B (f x)).source) ∧
      (∀ t ∈ c.source, (c t).1 = chartAt B (f x) (f t)) ∧
      (∀ t ∈ c.source, ∀ v,
        D (B × W) (B × W) c t (Complex.I • v) = Complex.I • D (B × W) (B × W) c t v) := by
  let a := chartAt B (f x)
  let c := chartAt (B × W) x
  have ha : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ a a.source := contMDiffOn_chart
  have ha' : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ a.symm a.target := contMDiffOn_chart_symm
  have hc : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ c c.source := contMDiffOn_chart
  have hc' : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have hfx : f x ∈ a.source := mem_chart_source _ _
  let r : (B × W) → B := a ∘ f ∘ c.symm
  have ht : ∀ᶠ y in 𝓝 (c x), f (c.symm y) ∈ a.source ∧ ContDiffAt ℝ ∞ r y := by
    have hm : f (c.symm (c x)) ∈ a.source := by rwa [c.left_inv hx]
    have hfc := hf.continuous.continuousAt.comp (c.continuousAt_symm (c.map_source hx))
    filter_upwards [c.open_target.eventually_mem (c.map_source hx),
      hfc.eventually (a.open_source.eventually_mem hm)] with y hy hy'
    exact ⟨hy', ((ha.contMDiffAt (a.open_source.mem_nhds hy')).comp y
      ((hf _).comp y (hc'.contMDiffAt (c.open_target.mem_nhds hy)))).contDiffAt⟩
  have read (y : T) (hy : y ∈ c.source) (hfy : f y ∈ a.source)
      (hr : ContDiffAt ℝ ∞ r (c y)) (v : B × W) :
      fderiv ℝ r (c y) (D (B × W) (B × W) c y v) =
        D B B a (f y) (D (B × W) B f y v) := by
    have hcomp : r ∘ c =ᶠ[𝓝 y] a ∘ f :=
      (c.open_source.eventually_mem hy).mono fun t h => congrArg (a ∘ f) (c.left_inv h)
    have h := hcomp.mfderiv_eq (I := 𝓘(ℝ,B × W)) (I' := 𝓘(ℝ,B))
    have h₁ := (hc.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have h₂ := (ha.contMDiffAt (a.open_source.mem_nhds hfy)).mdifferentiableAt (by simp)
    rw [mfderiv_comp _ (hr.contMDiffAt.mdifferentiableAt (by simp)) h₁,
      mfderiv_comp _ h₂ (hf.mdifferentiable (by simp) y),mfderiv_eq_fderiv (f := r)] at h
    exact DFunLike.congr_fun h v
  have lin (y : T) (hy : y ∈ c.source) (hfy : f y ∈ a.source)
      (hr : ContDiffAt ℝ ∞ r (c y)) (v : B × W) :
      fderiv ℝ r (c y) (Complex.I • v) = Complex.I • fderiv ℝ r (c y) v := by
    have hv : D (B × W) (B × W) c y (chartInverse c y v) = v :=
      forward_chartInverse c hc hc' y hy v
    have hI := chartAt_deriv_I x y hy (chartInverse c y v)
    rw [show chartAt (B × W) x = c from rfl,hv] at hI
    rw [← hI,read y hy hfy hr,linear,chartAt_deriv_I (f x) (f y) hfy,
      ← read y hy hfy hr,hv]
  have surj : Function.Surjective (fderiv ℝ r (c x)) := by
    intro b
    obtain ⟨v,hv⟩ := onto x (chartInverse a (f x) b)
    exact ⟨_, (read x hx hfx ht.self_of_nhds.2 v).trans
      ((congrArg (D B B a (f x)) hv).trans (forward_chartInverse a ha ha' _ hfx b))⟩
  obtain ⟨e,R,he,fr,inv,hm,pr⟩ :=
    complex_projection_coordinates ht (lin x hx hfx ht.self_of_nhds.2) surj
  have maps (y : T) (hy : y ∈ (c.trans e).source) : f y ∈ a.source := by
    have h := (hm (c y) hy.2).1
    rwa [c.left_inv hy.1] at h
  refine ⟨c.trans e,⟨hx,he⟩,?_,?_,maps,?_,?_⟩
  · exact fr.contMDiffOn.comp (hc.mono (fun _ h => h.1)) fun _ h => h.2
  · exact hc'.comp (inv.contMDiffOn.mono (fun _ h => h.1)) fun _ h => h.2
  · intro y hy
    change (e (c y)).1 = _
    rw [pr]
    exact congrArg (a ∘ f) (c.left_inv hy.1)
  intro y hy v
  have hr := (hm (c y) hy.2).2
  have hR := ((hr.differentiableAt (by simp)).hasFDerivAt.prodMk
    (R.restrictScalars ℝ).hasFDerivAt)
  have hd : HasFDerivAt e ((fderiv ℝ r (c y)).prod (R.restrictScalars ℝ)) (c y) := by
    rw [pr]
    exact hR
  have h := mfderiv_comp y hd.differentiableAt.mdifferentiableAt
    ((hc.contMDiffAt (c.open_source.mem_nhds hy.1)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv (f := ⇑e),hd.fderiv] at h
  have d (u : B × W) : D (B × W) (B × W) (c.trans e) y u =
      (fderiv ℝ r (c y) (D (B × W) (B × W) c y u), R (D (B × W) (B × W) c y u)) :=
    DFunLike.congr_fun h u
  rw [d,d,chartAt_deriv_I x y hy.1,lin y hy.1 (maps y hy) hr,map_smul R]
  rfl

end NonlinearBKNMorphism.Coupling.Global
