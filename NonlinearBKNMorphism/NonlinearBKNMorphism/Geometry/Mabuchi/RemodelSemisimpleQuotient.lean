import NonlinearBKNMorphism.Algebra.LieAlgebras.ReductiveComplexGroup
import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn
import Mathlib.Analysis.Calculus.FDeriv.Equiv

noncomputable section
open NonlinearHodge.PaperGeometry Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace RemodelLie

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {P : Type*} [TopologicalSpace P]
    [ChartedSpace W P]

/-- The preferred charts transported by a fixed linear equivalence. -/
abbrev charts (e : W ≃L[ℂ] V) (P : Type*) [TopologicalSpace P]
    [ChartedSpace W P] : ChartedSpace V P where
  atlas := range fun x : P => (chartAt W x).trans e.toHomeomorph.toOpenPartialHomeomorph
  chartAt x := (chartAt W x).trans e.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source W x,mem_univ _⟩
  chart_mem_atlas x := ⟨x,rfl⟩

theorem manifold (e : W ≃L[ℂ] V) [IsManifold 𝓘(ℂ,W) ∞ P] :
    letI := charts e P
    IsManifold 𝓘(ℂ,V) ∞ P := by
  let inst := charts e P
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have hz' : e.symm z ∈ ((chartAt W x).symm.trans (chartAt W y)).source :=
    ⟨hz.1.1.2,hz.1.2.1⟩
  have hc := ModelWithCorners.contDiffWithinAt_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ,W)) (n := ∞) x)
    (IsManifold.chart_mem_maximalAtlas y) (x := e.symm z)
    (by rw [ModelWithCorners.extendCoordChange_source]; exact ⟨e.symm z,hz',rfl⟩)
  rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at hc
  exact (e.contDiff.contDiffAt.comp z
    (hc.comp z e.symm.contDiff.contDiffAt)).contDiffWithinAt

theorem toNew (e : W ≃L[ℂ] V) :
    letI := charts e P
    MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,V) (id : P → P) := by
  let inst := charts e P
  intro x
  rw [mdifferentiableAt_iff]
  refine ⟨continuousAt_id,?_⟩
  apply DifferentiableAt.differentiableWithinAt
  apply e.differentiableAt.congr_of_eventuallyEq
  filter_upwards [(chartAt W x).open_target.eventually_mem
    ((chartAt W x).map_source (mem_chart_source W x))] with z hz
  exact congrArg e ((chartAt W x).right_inv hz)

theorem toOld (e : W ≃L[ℂ] V) :
    letI := charts e P
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) (id : P → P) := by
  let inst := charts e P
  intro x
  rw [mdifferentiableAt_iff]
  refine ⟨continuousAt_id,?_⟩
  apply DifferentiableAt.differentiableWithinAt
  apply e.symm.differentiableAt.congr_of_eventuallyEq
  have hs : e.symm (e (chartAt W x x)) ∈ (chartAt W x).target := by
    rw [e.symm_apply_apply]
    exact (chartAt W x).map_source (mem_chart_source W x)
  filter_upwards [e.symm.continuous.continuousAt.eventually
    ((chartAt W x).open_target.eventually_mem hs)] with z hz
  exact (chartAt W x).right_inv hz

private theorem chartD_formula {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
    {f : P → N} {x : P} (hc : ContinuousAt f x) :
    chartD W V f x = fderiv ℂ (chartAt V (f x) ∘ f ∘ (chartAt W x).symm) (chartAt W x x) := by
  by_cases h : MDifferentiableAt 𝓘(ℂ,W) 𝓘(ℂ,V) f x
  · unfold chartD
    rw [h.mfderiv_abuse,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
    rfl
  · unfold chartD
    rw [mfderiv_zero_of_not_mdifferentiableAt h]
    symm
    apply fderiv_zero_of_not_differentiableAt
    intro hd
    apply h
    rw [mdifferentiableAt_iff]
    exact ⟨hc,hd.differentiableWithinAt⟩

private theorem chartD_zero {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
    {f : P → N} {x : P} (hc : ¬ ContinuousAt f x) :
    chartD W V f x = 0 :=
  mfderiv_zero_of_not_mdifferentiableAt (fun h => hc h.continuousAt)

theorem conjugateD (e : W ≃L[ℂ] V) (f : P → P) (x : P) (v : W) :
    letI := charts e P
    chartD V V f x (e v) = e (chartD W W f x v) := by
  let inst := charts e P
  by_cases hc : ContinuousAt f x
  · rw [chartD_formula hc,chartD_formula hc]
    let g := chartAt W (f x) ∘ f ∘ (chartAt W x).symm
    change fderiv ℂ (e ∘ g ∘ e.symm) (e (chartAt W x x)) (e v) = _
    rw [e.comp_fderiv,e.symm.comp_right_fderiv,e.symm_apply_apply]
    exact congrArg e (congrArg (fderiv ℂ g (chartAt W x x)) (e.symm_apply_apply v))
  · rw [chartD_zero hc,chartD_zero hc]
    exact (map_zero e).symm

theorem valueD (e : W ≃L[ℂ] V) (f : P → W) (x : P) (v : W) :
    letI := charts e P
    chartD V V (e ∘ f) x (e v) = e (chartD W W f x v) := by
  let inst := charts e P
  by_cases hc : ContinuousAt f x
  · have hc' : ContinuousAt (e ∘ f) x := e.continuous.continuousAt.comp hc
    rw [chartD_formula hc',chartD_formula hc]
    let g := f ∘ (chartAt W x).symm
    change fderiv ℂ (e ∘ g ∘ e.symm) (e (chartAt W x x)) (e v) = _
    rw [e.comp_fderiv,e.symm.comp_right_fderiv,e.symm_apply_apply]
    exact congrArg e (congrArg (fderiv ℂ g (chartAt W x x)) (e.symm_apply_apply v))
  · have hc' : ¬ ContinuousAt (e ∘ f) x := by
      intro h
      apply hc
      simpa only [Function.comp_def,e.symm_apply_apply] using e.symm.continuous.continuousAt.comp h
    rw [chartD_zero hc',chartD_zero hc]
    exact (map_zero e).symm

variable [Group P]

theorem bracket (e : W ≃L[ℂ] V) (x y : W) :
    letI := charts e P
    groupBracket V P (e x) (e y) = e (groupBracket W P x y) := by
  let inst := charts e P
  unfold groupBracket
  have he : (fun g : P => chartD V V (conjBy g) 1 (e y)) =
      e ∘ (fun g : P => chartD W W (conjBy g) 1 y) :=
    funext fun g => conjugateD e (conjBy g) 1 y
  rw [he]
  exact valueD e _ 1 x

theorem semisimple (e : W ≃L[ℂ] V) (h : Semisimple W P) :
    letI := charts e P
    Semisimple V P := by
  let inst := charts e P
  intro A ha hs
  let L := e.toLinearEquiv.toLinearMap
  let B := A.comap L
  have hideal : ∀ x y : W, y ∈ B → groupBracket W P x y ∈ B := by
    intro x y hy
    change e (groupBracket W P x y) ∈ A
    rw [← bracket e x y]
    exact ha _ _ hy
  have hs' (n : ℕ) : derivedSeries W P B n ≤ (derivedSeries V P A n).comap L := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      change derivedStep W P (derivedSeries W P B n) ≤
        (derivedStep V P (derivedSeries V P A n)).comap L
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      change e (groupBracket W P x y) ∈ derivedStep V P (derivedSeries V P A n)
      exact Submodule.subset_span ⟨e x,ih hx,e y,ih hy,bracket e x y⟩
  obtain ⟨n,hn⟩ := hs
  have hb : B = ⊥ := by
    apply h B hideal
    refine ⟨n,bot_unique ?_⟩
    intro z hz
    have hz' : e z ∈ derivedSeries V P A n := hs' n hz
    rw [hn,Submodule.mem_bot] at hz'
    exact (Submodule.mem_bot ℂ).mpr (e.injective (hz'.trans (map_zero e).symm))
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  have hx : x ∈ B := hy
  rw [hb,Submodule.mem_bot] at hx
  rw [hx,map_zero]
  exact Submodule.zero_mem _

/-- Transport the quotient map by changing just the model of its
semisimple factor. Neither the underlying homomorphism nor the local
inverse branches change as functions. -/
theorem finiteQuotient {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] {r : ℕ}
    (e : W ≃L[ℂ] V) (q : Torus r × P →* G) (hq : FiniteCentralQuotient E W q) :
    letI := charts e P
    FiniteCentralQuotient E V q := by
  let inst := charts e P
  obtain ⟨hs,hf,hc,Q,h₁,h₂,h₃⟩ := hq
  refine ⟨hs,hf,hc,Q,h₁,?_,?_⟩
  · intro a
    have hi : MDifferentiable 𝓘(ℂ,Vec r) 𝓘(ℂ,Vec r) (id : Vec r → Vec r) :=
      mdifferentiable_id
    exact (h₂ a).comp (asPoint a) ((hi.prodMap (toOld (P := P) e)) (asPoint a))
  · intro a
    obtain ⟨p,hp,hT,hS,hr,hl⟩ := h₃ a
    exact ⟨p,hp,hT,(toNew (P := P) e _).comp (q a) hS,hr,hl⟩

end RemodelLie

/-- Re-express the semisimple factor of a finite central quotient in
the finite complex coordinate model used by the central return theorem. -/
theorem remodelSemisimpleQuotient (G S : ComplexManifold.{0})
    [Group G.carrier] [Group S.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    [LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier]
    (r : ℕ) (q : (Fin r → ℂˣ) × S.carrier →* G.carrier)
    (h : Semisimple S.model S.carrier)
    (hq : FiniteCentralQuotient G.model S.model q) :
    IsComplexReductive G.model G.carrier := by
  let n := Module.finrank ℂ S.model
  let e : S.model ≃L[ℂ] Vec n := (Module.finBasis ℂ S.model).equivFun.toContinuousLinearEquiv
  have hmul : HolMul G.model G.carrier :=
    (contMDiff_mul (I := 𝓘(ℂ,G.model)) (n := ⊤)).mdifferentiable (by simp)
  have hinv : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) (fun a : G.carrier => a⁻¹) :=
    (contMDiff_inv (I := 𝓘(ℂ,G.model)) (n := ⊤)).mdifferentiable (by simp)
  have hmul' : HolMul S.model S.carrier :=
    (contMDiff_mul (I := 𝓘(ℂ,S.model)) (n := ⊤)).mdifferentiable (by simp)
  have hinv' : MDifferentiable 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) (fun a : S.carrier => a⁻¹) :=
    (contMDiff_inv (I := 𝓘(ℂ,S.model)) (n := ⊤)).mdifferentiable (by simp)
  let inst := RemodelLie.charts e S.carrier
  have old := RemodelLie.toOld (P := S.carrier) e
  have new := RemodelLie.toNew (P := S.carrier) e
  refine ⟨hmul,hinv,r,n,S.carrier,inferInstance,inferInstance,inst,S.hausdorff,S.countableBasis,
    RemodelLie.manifold e,?_,?_,RemodelLie.semisimple e h,q,RemodelLie.finiteQuotient e q hq⟩
  · exact new.comp (hmul'.comp (old.prodMap old))
  · exact new.comp (hinv'.comp old)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
