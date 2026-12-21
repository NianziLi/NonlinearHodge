import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexSubmersionChart
import NonlinearBKNMorphism.Geometry.Subfibrations.AdaptedMatrix

/-!
Projection coordinates for an arbitrary finite-dimensional complex source
model. The source and the base need not be in the same universe. The rank
model for the relative directions is chosen from the differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Bochner.MetricTensor Bochner.FiberBlocks NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology

variable {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

local instance familyProjectionBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance familyProjectionFiberRank : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

open NonlinearBKNMorphism.Subfibrations

local notation "K₀" => RankModel ℂ (Module.finrank ℂ E - Module.finrank ℂ B)
local notation "R₀" => B × K₀

private theorem projection_split (L : E →L[ℝ] B)
    (lin : ∀ v, L (Complex.I • v) = Complex.I • L v) (surj : Function.Surjective L) :
    ∃ q : E →L[ℂ] K₀, (L.prod (q.restrictScalars ℝ)).IsInvertible := by
  let A : E →L[ℂ] B := {
    toFun := L
    map_add' := map_add L
    map_smul' := fun c v => by
      change L (c • v) = c • L v
      rw [complex_smul_split c v, complex_smul_split c (L v),map_add,map_smul,map_smul,lin]
    cont := L.continuous }
  obtain ⟨q,hq⟩ := Adapted.choose_kernel A surj
  have hle : Module.finrank ℂ B ≤ Module.finrank ℂ E :=
    A.toLinearMap.finrank_le_finrank_of_surjective surj
  have he : Module.finrank ℂ E = Module.finrank ℂ R₀ := by
    simp only [Module.finrank_prod,RankModel,Module.finrank_pi,Fintype.card_fin]
    omega
  let M := (A.prod q).toLinearMap
  have hi : Function.Injective M := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    exact hq v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  let Z := LinearEquiv.ofBijective M ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩
  refine ⟨q,(Z.restrictScalars ℝ).toContinuousLinearEquiv,?_⟩
  exact ContinuousLinearMap.ext fun _ => rfl

private theorem block_coordinates {r : E → B} {z : E}
    {good : E → Prop}
    (h : ∀ᶠ y in 𝓝 z, good y ∧ ContDiffAt ℝ ∞ r y)
    (lin : ∀ v, fderiv ℝ r z (Complex.I • v) = Complex.I • fderiv ℝ r z v)
    (surj : Function.Surjective (fderiv ℝ r z)) :
    ∃ (e : OpenPartialHomeomorph E R₀) (R : E →L[ℂ] K₀),
      z ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y ∈ e.source, good y ∧ ContDiffAt ℝ ∞ r y) ∧
      ⇑e = fun y => (r y,R y) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨R,Z,eq⟩ := projection_split _ lin surj
  let L := R.restrictScalars ℝ
  let k (y : E) := (r y,L y)
  have hk : ContDiffAt ℝ ∞ k z := h.self_of_nhds.2.prodMk L.contDiff.contDiffAt
  have hd : HasFDerivAt k Z.toContinuousLinearMap z := by
    rw [eq]
    exact (h.self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt.prodMk L.hasFDerivAt
  have hi : (fderiv ℝ k z).IsInvertible := ⟨Z,hd.fderiv.symm⟩
  obtain ⟨U,hU,oU,hz⟩ := eventually_nhds_iff.mp
    (h.and ((hk.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds))
  let c := hk.toOpenPartialHomeomorph k hd (by simp)
  let e := c.restrOpen U oU
  have regular (y : E) (hy : y ∈ e.source) : ContDiffAt ℝ ∞ e y :=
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

variable {T S : Type*} [TopologicalSpace T] [ChartedSpace E T]
    [IsManifold 𝓘(ℂ,E) 1 T] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] {f : T → S}

local instance familyProjectionSourceReal : IsManifold 𝓘(ℝ,E) ∞ T := Graphs.realBaseSmooth E T
local instance familyProjectionBaseReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- A real-smooth submersion with complex-linear differential admits
local projection coordinates compatible with the complex structures. -/
theorem family_submersion_chart
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f)
    (linear : ∀ x v, D E B f x (Complex.I • v) = Complex.I • D E B f x v)
    (onto : ∀ x, Function.Surjective (D E B f x)) (x : T) :
    ∃ c : OpenPartialHomeomorph T R₀, x ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,R₀) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ,R₀) 𝓘(ℝ,E) ∞ c.symm c.target ∧
      (∀ t ∈ c.source, f t ∈ (chartAt B (f x)).source) ∧
      (∀ t ∈ c.source, (c t).1 = chartAt B (f x) (f t)) ∧
      (∀ t ∈ c.source, ∀ v,
        D E R₀ c t (Complex.I • v) = Complex.I • D E R₀ c t v) := by
  let a := chartAt B (f x)
  let c := chartAt E x
  have ha : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ a a.source := contMDiffOn_chart
  have ha' : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ a.symm a.target := contMDiffOn_chart_symm
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source := contMDiffOn_chart
  have hc' : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have hfx : f x ∈ a.source := mem_chart_source _ _
  let r : E → B := a ∘ f ∘ c.symm
  have ht : ∀ᶠ y in 𝓝 (c x), f (c.symm y) ∈ a.source ∧ ContDiffAt ℝ ∞ r y := by
    have hm : f (c.symm (c x)) ∈ a.source := by rwa [c.left_inv hx]
    have hfc := hf.continuous.continuousAt.comp (c.continuousAt_symm (c.map_source hx))
    filter_upwards [c.open_target.eventually_mem (c.map_source hx),
      hfc.eventually (a.open_source.eventually_mem hm)] with y hy hy'
    exact ⟨hy', ((ha.contMDiffAt (a.open_source.mem_nhds hy')).comp y
      ((hf _).comp y (hc'.contMDiffAt (c.open_target.mem_nhds hy)))).contDiffAt⟩
  have read (y : T) (hy : y ∈ c.source) (hfy : f y ∈ a.source)
      (hr : ContDiffAt ℝ ∞ r (c y)) (v : E) :
      fderiv ℝ r (c y) (D E E c y v) =
        D B B a (f y) (D E B f y v) := by
    have hcomp : r ∘ c =ᶠ[𝓝 y] a ∘ f :=
      (c.open_source.eventually_mem hy).mono fun t h => congrArg (a ∘ f) (c.left_inv h)
    have h := hcomp.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,B))
    have h₁ := (hc.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have h₂ := (ha.contMDiffAt (a.open_source.mem_nhds hfy)).mdifferentiableAt (by simp)
    rw [mfderiv_comp _ (hr.contMDiffAt.mdifferentiableAt (by simp)) h₁,
      mfderiv_comp _ h₂ (hf.mdifferentiable (by simp) y),mfderiv_eq_fderiv (f := r)] at h
    exact DFunLike.congr_fun h v
  have lin (y : T) (hy : y ∈ c.source) (hfy : f y ∈ a.source)
      (hr : ContDiffAt ℝ ∞ r (c y)) (v : E) :
      fderiv ℝ r (c y) (Complex.I • v) = Complex.I • fderiv ℝ r (c y) v := by
    have hv : D E E c y (chartInverse c y v) = v :=
      forward_chartInverse c hc hc' y hy v
    have hI := chartAt_deriv_I x y hy (chartInverse c y v)
    rw [show chartAt E x = c from rfl,hv] at hI
    rw [← hI,read y hy hfy hr,linear,chartAt_deriv_I (f x) (f y) hfy,
      ← read y hy hfy hr,hv]
  have surj : Function.Surjective (fderiv ℝ r (c x)) := by
    intro b
    obtain ⟨v,hv⟩ := onto x (chartInverse a (f x) b)
    exact ⟨_, (read x hx hfx ht.self_of_nhds.2 v).trans
      ((congrArg (D B B a (f x)) hv).trans (forward_chartInverse a ha ha' _ hfx b))⟩
  obtain ⟨e,R,he,fr,inv,hm,pr⟩ :=
    block_coordinates ht (lin x hx hfx ht.self_of_nhds.2) surj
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
  have d (u : E) : D E R₀ (c.trans e) y u =
      (fderiv ℝ r (c y) (D E E c y u), R (D E E c y u)) :=
    DFunLike.congr_fun h u
  rw [d,d,chartAt_deriv_I x y hy.1,lin y hy.1 (maps y hy) hr,map_smul R]
  rfl

end NonlinearBKNMorphism.Coupling.Global

