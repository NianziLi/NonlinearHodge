import NonlinearBKNMorphism.Geometry.Coupling.GlobalPlots

/-!
# Exact two-forms tested on smooth plots

A primitive is a single covector field on the manifold. Its pullbacks
to all Euclidean plots are smooth and have the prescribed exterior
derivative. Transporting along a linear equivalence gives the same
identity on any finite-dimensional real parameter space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Set Subfibrations
open scoped Manifold ContDiff Topology

variable {A E C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {M X : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace A X]

/-- A covector viewed as an alternating form of degree one. -/
def asOne : (C →L[ℝ] ℝ) ≃ₗᵢ[ℝ] C [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE 0

/-- The pullback of a covector field, in the real tangent model. -/
def plotOne (η : M → E →L[ℝ] ℝ) (p : C → M) (x : C) : C →L[ℝ] ℝ :=
  (η (p x)).comp (Coupling.Global.D C E p x)

/-- A global primitive with the exterior derivative tested in all
Euclidean dimensions. -/
def PrimitiveOf (η : M → E →L[ℝ] ℝ) (Ω : TwoForm E M) : Prop :=
  ∀ {n : ℕ} (p : (Fin n → ℝ) → M) (U : Set (Fin n → ℝ)), IsOpen U →
    ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ p U →
    ContDiffOn ℝ ∞ (plotOne η p) U ∧
      ∀ x ∈ U, extDeriv (asOne ∘ plotOne η p) x = Coupling.Global.plot Ω p x

/-- Existence of a single global primitive. -/
def ExactTwo (Ω : TwoForm E M) : Prop :=
  ∃ η : M → E →L[ℝ] ℝ, PrimitiveOf η Ω

private theorem smooth_asOne {φ : C → C →L[ℝ] ℝ} {x : C}
    (h : ContDiffAt ℝ ∞ φ x) : ContDiffAt ℝ ∞ (asOne ∘ φ) x :=
  asOne.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x h

theorem extDeriv_asOne {φ : C → C →L[ℝ] ℝ} {x : C}
    (h : DifferentiableAt ℝ φ x) (v w : C) :
    extDeriv (asOne ∘ φ) x ![v, w] = fderiv ℝ φ x v w - fderiv ℝ φ x w v := by
  let L := (asOne (C := C)).toContinuousLinearEquiv.toContinuousLinearMap
  change extDeriv (L ∘ φ) x ![v, w] = _
  rw [extDeriv, fderiv_comp x L.differentiableAt h, L.fderiv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
  rfl

variable {η : M → E →L[ℝ] ℝ} {Ω : TwoForm E M}

/-- Precomposition of a one-form on a plot by a change of parameters. -/
theorem plotOne_comp {p : C → M} {g : A → C} {x : A} (η : M → E →L[ℝ] ℝ)
    (hp : MDifferentiableAt 𝓘(ℝ, C) 𝓘(ℝ, E) p (g x)) (hg : DifferentiableAt ℝ g x) :
    plotOne η (p ∘ g) x = (plotOne η p (g x)).comp (fderiv ℝ g x) := by
  unfold plotOne Coupling.Global.D
  rw [mfderiv_comp x hp hg.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- The exterior derivative identity on arbitrary finite-dimensional plots. -/
theorem PrimitiveOf.extDeriv_plot [FiniteDimensional ℝ C] (h : PrimitiveOf η Ω)
    {p : C → M} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, E) ∞ p U) (x : C) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (plotOne η p) x ∧
      extDeriv (asOne ∘ plotOne η p) x = Coupling.Global.plot Ω p x := by
  let n := Module.finrank ℝ C
  let e : C ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ C).equivFun.toContinuousLinearEquiv
  let q := p ∘ e.symm
  let W := e.symm ⁻¹' U
  have hw : IsOpen W := ho.preimage e.symm.continuous
  have hq : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ q W :=
    hp.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  have he : MapsTo e U W := fun z hz => by simpa [W] using hz
  have hqe : q ∘ e = p := by funext z; simp [q]
  have hd (z : C) (hz : z ∈ U) : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) q (e z) :=
    (hq.contMDiffAt (hw.mem_nhds (he hz))).mdifferentiableAt (by simp)
  have eq : plotOne η p =ᶠ[𝓝 x]
      fun z => (plotOne η q (e z)).comp e.toContinuousLinearMap := by
    filter_upwards [ho.mem_nhds hx] with z hz
    have a := plotOne_comp η (hd z hz) (e.differentiable z)
    rwa [hqe, e.fderiv] at a
  obtain ⟨hs, ht⟩ := h q W hw hq
  have hq' := hs.contDiffAt (hw.mem_nhds (he hx))
  constructor
  · exact ((hq'.comp x e.contDiff.contDiffAt).clm_comp contDiffAt_const).congr_of_eventuallyEq eq
  · have heq : asOne ∘ plotOne η p =ᶠ[𝓝 x] fun z =>
        ((asOne ∘ plotOne η q) (e z)).compContinuousLinearMap (fderiv ℝ e z) := by
      filter_upwards [eq] with z hz
      simp only [Function.comp_apply, hz, e.fderiv]
      rfl
    have d := Coupling.Global.plot_comp Ω (hd x hx) (e.differentiable x)
    rw [hqe] at d
    rw [heq.extDeriv_eq, extDeriv_pullback ((smooth_asOne hq').differentiableAt
      (by simp)) (e.contDiff.contDiffAt (x := x)) le_rfl, ht _ (he hx)]
    exact d.symm

/-- The two constant directions formula for the derivative of a primitive. -/
theorem PrimitiveOf.plot [FiniteDimensional ℝ C] (h : PrimitiveOf η Ω)
    {p : C → M} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, E) ∞ p U) (x : C) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (plotOne η p) x ∧ ∀ v w,
      fderiv ℝ (plotOne η p) x v w - fderiv ℝ (plotOne η p) x w v =
        Coupling.Global.plot Ω p x ![v, w] := by
  obtain ⟨hs, hd⟩ := h.extDeriv_plot ho hp x hx
  refine ⟨hs, fun v w => ?_⟩
  rw [← hd, extDeriv_asOne (hs.differentiableAt (by simp))]

/-- A smooth pullback preserves the specified primitive. -/
theorem PrimitiveOf.pull (h : PrimitiveOf η Ω) {f : X → M}
    (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ f) :
    PrimitiveOf (fun x => (η (f x)).comp (Coupling.Global.D A E f x)) (pullTwo A f Ω) := by
  intro n p U ho hp
  obtain ⟨hs, ht⟩ := h (f ∘ p) U ho (hf.comp_contMDiffOn hp)
  have eq : EqOn (plotOne (fun x => (η (f x)).comp (Coupling.Global.D A E f x)) p)
      (plotOne η (f ∘ p)) U := by
    intro x hx
    unfold plotOne Coupling.Global.D
    rw [mfderiv_comp x ((hf (p x)).mdifferentiableAt (by simp))
      ((hp.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))]
    rfl
  refine ⟨hs.congr eq, fun x hx => ?_⟩
  have he := (eq.eventuallyEq_of_mem (ho.mem_nhds hx)).fun_comp asOne
  rw [he.extDeriv_eq, ht x hx]
  exact (onPlot_pullTwo hf Ω ho hp hx).symm

theorem ExactTwo.pull (h : ExactTwo Ω) {f : X → M}
    (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ f) : ExactTwo (pullTwo A f Ω) := by
  obtain ⟨η, hη⟩ := h
  exact ⟨_, hη.pull hf⟩

theorem ExactTwo.smooth (h : ExactTwo Ω) : SmoothTwo Ω := by
  obtain ⟨η, hη⟩ := h
  intro n p U ho hp x hx
  obtain ⟨hs, ht⟩ := hη p U ho hp
  have hα := smooth_asOne (hs.contDiffAt (ho.mem_nhds hx))
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin n → ℝ) ℝ (n := 1)
  have hd := L.contDiff.contDiffAt.comp x (hα.fderiv_right (m := ∞) (by simp))
  apply ContDiffAt.contDiffWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with z hz using (ht z hz).symm

theorem ExactTwo.closed (h : ExactTwo Ω) : ClosedTwo Ω := by
  obtain ⟨η, hη⟩ := h
  intro n p U ho hp x hx
  obtain ⟨hs, ht⟩ := hη p U ho hp
  have he : onPlot Ω p =ᶠ[𝓝 x] extDeriv (asOne ∘ plotOne η p) := by
    filter_upwards [ho.mem_nhds hx] with z hz using (ht z hz).symm
  rw [he.extDeriv_eq]
  exact extDeriv_extDeriv_apply (smooth_asOne (hs.contDiffAt (ho.mem_nhds hx))) (by simp)

end NonlinearBKNMorphism.Bochner

