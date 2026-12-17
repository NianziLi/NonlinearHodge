import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicPrincipalDivision
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {P E X ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {D : Charts X (Fin 2 → ℝ) κ₀}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {x : V} {s t : V → P} {u : FixedTensor ι E Z}

private theorem division_line {f : V → E} (v : V) (J : E →L[ℝ] E)
    (hf : DifferentiableAt ℝ f x)
    (h : ∀ w, fderiv ℝ f x (Complex.I • w) = J (fderiv ℝ f x w)) :
    DifferentiableAt ℝ (fun w : ℂ => f (x + w • v)) 0 ∧
      ∀ w : ℂ, fderiv ℝ (fun a : ℂ => f (x + a • v)) 0 (Complex.I * w) =
        J (fderiv ℝ (fun a : ℂ => f (x + a • v)) 0 w) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let l := fun z : ℂ => x + z • v
  have hl : HasFDerivAt l L 0 := L.hasFDerivAt.const_add x
  have h' : DifferentiableAt ℝ f (l 0) := by simpa [l] using hf
  have d := h'.hasFDerivAt.comp 0 (hl.restrictScalars ℝ)
  refine ⟨d.differentiableAt,fun w => ?_⟩
  change fderiv ℝ (f ∘ l) 0 (Complex.I * w) = J (fderiv ℝ (f ∘ l) 0 w)
  rw [d.fderiv]
  change fderiv ℝ f (l 0) ((Complex.I * w) • v) = J (fderiv ℝ f (l 0) (w • v))
  rw [show l 0 = x by simp [l],mul_smul,h]

/-- The complex structure in the principal bundle is frozen at the
point of differentiation. In particular the same argument applies to
local sections over a product of a curve and a parameter space. -/
theorem fixedPair.division_at (pr : Principal A D H)
    (hc : ComplexSemisimple H e) (hp : fixedPair A H e F u)
    {g : V → G} (hg : RealGroupAt H g x)
    (hs : ContinuousAt s x)
    (ds : ∀ i, s x ∈ (A.c i).source →
      DifferentiableAt ℝ (A.c i ∘ s) x ∧ ∀ v : V,
      fderiv ℝ (A.c i ∘ s) x (Complex.I • v) =
        u.J i (A.c i (s x)) (fderiv ℝ (A.c i ∘ s) x v))
    (dt : ∀ i, t x ∈ (A.c i).source →
      DifferentiableAt ℝ (A.c i ∘ t) x ∧ ∀ v : V,
      fderiv ℝ (A.c i ∘ t) x (Complex.I • v) =
        u.J i (A.c i (t x)) (fderiv ℝ (A.c i ∘ t) x v))
    (ht : ∀ᶠ y in 𝓝 x, t y = A.R (g y) (s y)) :
    ∀ k, g x ∈ (H.c k).source → DifferentiableAt ℂ (H.c k ∘ g) x := by
  intro k hk
  apply differentiableAt_complex_of_real (hg.2 k hk)
  intro v
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let l := fun z : ℂ => x + z • v
  have hl : HasFDerivAt l L 0 := L.hasFDerivAt.const_add x
  have h₀ : l 0 = x := by simp [l]
  have hcl : Tendsto l (𝓝 0) (𝓝 x) := by simpa only [h₀] using hl.continuousAt.tendsto
  have hg' : RealGroupAt H (g ∘ l) 0 := by
    have h : RealGroupAt H g (l 0) := by rwa [h₀]
    exact ⟨h.1.comp hl.continuousAt,fun i hi =>
      (h.2 i hi).comp _ (hl.differentiableAt.restrictScalars ℝ)⟩
  have hs' : ContinuousAt (s ∘ l) 0 := (show ContinuousAt s (l 0) by rwa [h₀]).comp hl.continuousAt
  have hu := fixedPair.holomorphic_division pr hc hp (s ∘ l) (g ∘ l) hg' hs'
  have h₁ : ∀ i, (s ∘ l) 0 ∈ (A.c i).source →
      DifferentiableAt ℝ (A.c i ∘ (s ∘ l)) 0 ∧ ∀ w : ℂ,
      fderiv ℝ (A.c i ∘ (s ∘ l)) 0 (Complex.I*w) =
        u.J i (A.c i ((s ∘ l) 0)) (fderiv ℝ (A.c i ∘ (s ∘ l)) 0 w) := by
    intro i hi
    have h : (s ∘ l) 0 = s x := congrArg s h₀
    rw [h] at hi ⊢
    exact division_line v _ (ds i hi).1 (ds i hi).2
  specialize hu h₁
  let a := fun z => A.R ((g ∘ l) z) ((s ∘ l) z)
  have ha : a =ᶠ[𝓝 (0:ℂ)] (t ∘ l) := (hcl.eventually ht).mono fun _ h => h.symm
  have h₂ : ∀ i, a 0 ∈ (A.c i).source →
      DifferentiableAt ℝ (A.c i ∘ a) 0 ∧ ∀ w : ℂ,
      fderiv ℝ (A.c i ∘ a) 0 (Complex.I*w) =
        u.J i (A.c i (a 0)) (fderiv ℝ (A.c i ∘ a) 0 w) := by
    intro i hi
    have h : a 0 = t x := ha.self_of_nhds.trans (congrArg t h₀)
    rw [h] at hi ⊢
    have d := division_line v _ (dt i hi).1 (dt i hi).2
    have h' : A.c i ∘ a =ᶠ[𝓝 (0:ℂ)] A.c i ∘ (t ∘ l) := ha.fun_comp _
    rw [h'.fderiv_eq]
    exact ⟨d.1.congr_of_eventuallyEq h',d.2⟩
  have hd : DifferentiableAt ℂ ((H.c k ∘ g) ∘ l) 0 :=
    (hu h₂).2 k (by simpa only [Function.comp_apply,h₀] using hk)
  let B := fderiv ℂ ((H.c k ∘ g) ∘ l) 0
  have he := (hd.hasFDerivAt.restrictScalars ℝ).unique
    ((show DifferentiableAt ℝ (H.c k ∘ g) (l 0) by rw [h₀]; exact hg.2 k hk).hasFDerivAt.comp
      0 (hl.restrictScalars ℝ))
  have he' (w : ℂ) : B w = fderiv ℝ (H.c k ∘ g) x (w • v) := by
    rw [← h₀]
    exact DFunLike.congr_fun he w
  have hi := map_smul B Complex.I (1:ℂ)
  rw [smul_eq_mul,mul_one,he',he',one_smul] at hi
  exact hi

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
