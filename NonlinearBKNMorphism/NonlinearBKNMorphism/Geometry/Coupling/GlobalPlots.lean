import NonlinearBKNMorphism.Geometry.Coupling.Descent
import NonlinearBKNMorphism.Geometry.Subfibrations.Positive
import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle

/-!
# Two-forms and local sections

The input predicates are those of §5, evaluating forms on actual tangent
spaces and testing smoothness and closedness on all Euclidean plots.
We extend the tests to arbitrary finite-dimensional model spaces and
prove the descent of regularity and uniqueness under a smooth submersion.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Subfibrations
open scoped Manifold ContDiff Topology
variable {A B C V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M X S : Type*} [TopologicalSpace M] [ChartedSpace C M]
    [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace S] [ChartedSpace B S]

/-- Write the pointwise tangent map in the model spaces. This is
definitionally Mathlib's manifold derivative, with no change of frame. -/
abbrev D (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {X S : Type*}
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    (f : X → S) (x : X) : A →L[ℝ] B := mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f x

/-- The same differential form evaluated in arbitrary finite-dimensional
real parameters, not necessarily presented as a power of ℝ. -/
def plot (Ω : Subfibrations.TwoForm A X) (p : C → X) (t : C) : Coupling.TwoForm C :=
  (Ω (p t)).compContinuousLinearMap (D C A p t)

theorem plot_comp {p : C → X} {f : B → C} {z : B}
    (Ω : Subfibrations.TwoForm A X)
    (hp : MDifferentiableAt 𝓘(ℝ,C) 𝓘(ℝ,A) p (f z))
    (hf : DifferentiableAt ℝ f z) :
    plot Ω (p ∘ f) z = (plot Ω p (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
  unfold plot D
  rw [mfderiv_comp z hp hf.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

theorem regularity_plot [FiniteDimensional ℝ C]
    {Ω : Subfibrations.TwoForm A X} (hs : SmoothTwo Ω)
    {p : C → X} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,A) ∞ p U) :
    ContDiffOn ℝ ∞ (plot Ω p) U ∧ (ClosedTwo Ω → ∀ x ∈ U, extDeriv (plot Ω p) x = 0) := by
  let n := Module.finrank ℝ C
  let e : C ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ C).equivFun.toContinuousLinearEquiv
  let q := p ∘ e.symm
  let W := e.symm ⁻¹' U
  have hw : IsOpen W := ho.preimage e.symm.continuous
  have hq : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ,A) ∞ q W :=
    hp.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  have ht : ContDiffOn ℝ ∞ (plot Ω q) W := hs q W hw hq
  have he : MapsTo e U W := fun x hx => by simpa [W] using hx
  have eq : EqOn (plot Ω p)
      (fun x => (plot Ω q (e x)).compContinuousLinearMap e.toContinuousLinearMap) U := by
    intro x hx
    have d := plot_comp Ω ((hq.contMDiffAt (hw.mem_nhds (he hx))).mdifferentiableAt
      (by simp)) (e.differentiable x)
    rw [show (q ∘ e) = p by funext t; simp [q], e.fderiv] at d
    exact d
  constructor
  · exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ)
      e.toContinuousLinearMap).contDiff.comp_contDiffOn
      (ht.comp e.contDiff.contDiffOn he)).congr eq
  · intro hc x hx
    have hcl : ∀ x ∈ W, extDeriv (plot Ω q) x = 0 := hc q W hw hq
    have g := extDeriv_pullback ((ht.contDiffAt (hw.mem_nhds (he hx))).differentiableAt
      (by simp)) (e.contDiff.contDiffAt (x := x)) le_rfl
    simp only [e.fderiv, hcl _ (he hx)] at g
    have a := eq.eventuallyEq_of_mem (ho.mem_nhds hx)
    rw [a.extDeriv_eq]
    exact g.trans (ContinuousAlternatingMap.ext fun _ => rfl)

theorem smooth_closed_plot [FiniteDimensional ℝ C]
    {Ω : Subfibrations.TwoForm A X} (hs : SmoothTwo Ω) (hc : ClosedTwo Ω)
    {p : C → X} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,A) ∞ p U) :
    ContDiffOn ℝ ∞ (plot Ω p) U ∧ ∀ x ∈ U, extDeriv (plot Ω p) x = 0 :=
  ⟨(regularity_plot hs ho hp).1, (regularity_plot hs ho hp).2 hc⟩

/-- Evaluation in Mathlib's model for the tangent space. -/
abbrev val (Ω : Subfibrations.TwoForm A X) (x : X) : Coupling.TwoForm A := Ω x

theorem val_pull (f : X → S) (η : Subfibrations.TwoForm B S) (x : X) (a b : A) :
    val (pullTwo A f η) x ![a,b] = val η (f x) ![D A B f x a, D A B f x b] :=
  pullTwo_apply η f x a b

/-- The form annihilates every vector tangent to a fiber. -/
def Horizontal (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
    (f : X → S) (Ω : Subfibrations.TwoForm A X) : Prop :=
  ∀ x u v, D A B f x v = 0 → val Ω x ![u,v] = 0

theorem horizontal_congr {f : X → S} {Ω : Subfibrations.TwoForm A X} (hh : Horizontal B f Ω)
    {x : X} {u v a b : A} (hu : D A B f x u = D A B f x a)
    (hv : D A B f x v = D A B f x b) : val Ω x ![u,v] = val Ω x ![a,b] := by
  have key (i j k : A) (h : D A B f x i = D A B f x j) : val Ω x ![i,k] = val Ω x ![j,k] := by
    have l : val Ω x ![i-j,k] = 0 := by
      rw [swap_two (T := A), hh x k _ (by rw [map_sub, h, sub_self]), neg_zero]
    have e := add_left_two (T := A) (val Ω x) (i-j) j k
    rwa [sub_add_cancel, l, zero_add] at e
  rw [key u a v hu, swap_two (T := A), key v b a hv, swap_two (T := A), neg_neg]

/-- A genuine smooth right inverse on a neighborhood of each point.
No regularity is imposed away from the indicated open set. -/
def LocalSections (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {X S : Type*}
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    (f : X → S) : Prop :=
  ∀ s : S, ∃ (σ : S → X) (O : Set S), IsOpen O ∧ s ∈ O ∧
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ σ O ∧ EqOn (f ∘ σ) id O

theorem section_right {f : X → S} {σ : S → X} {s : S}
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hσ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ σ s)
    (h : f ∘ σ =ᶠ[𝓝 s] id) (v : B) :
    D A B f (σ s) (D B A σ s v) = v := by
  have he := h.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp s ((hf _).mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp)),
    mfderiv_id] at he
  exact DFunLike.congr_fun he v

theorem two_ext {Ω η : Coupling.TwoForm A} (h : ∀ a b, Ω ![a,b] = η ![a,b]) :
    Ω = η := by
  apply ContinuousAlternatingMap.ext
  intro z
  have e : z = ![z 0,z 1] := by funext i; fin_cases i <;> rfl
  rw [e, h]

/-- Test descent at a point on any one local section through it. -/
theorem along_section {Ω : Subfibrations.TwoForm A X} {f : X → S}
    (hh : Horizontal B f Ω) (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    {σ : S → X} {s : S} (hσ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ σ s)
    (h : f ∘ σ =ᶠ[𝓝 s] id) (η : Subfibrations.TwoForm B S) :
    val Ω (σ s) = val (pullTwo A f η) (σ s) ↔ val (pullTwo B σ Ω) s = val η s := by
  have hs : f (σ s) = s := h.eq_of_nhds
  constructor
  · intro eq
    apply two_ext
    intro a b
    rw [val_pull, eq, val_pull, section_right hf hσ h, section_right hf hσ h, hs]
  · intro eq
    apply two_ext
    intro a b
    have g := horizontal_congr hh (section_right hf hσ h (D A B f (σ s) a))
      (section_right hf hσ h (D A B f (σ s) b))
    rw [← g, val_pull, ← val_pull, eq, hs]

/-- Regularity and closedness descend along actual smooth local sections. -/
theorem regularity_of_pull {Ω : Subfibrations.TwoForm A X} {f : X → S}
    (hh : Horizontal B f Ω) (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (sec : LocalSections A B f) (hs : SmoothTwo Ω)
    {η : Subfibrations.TwoForm B S} (eq : Ω = pullTwo A f η) :
    SmoothTwo η ∧ (ClosedTwo Ω → ClosedTwo η) := by
  have loc {n : ℕ} (p : (Fin n → ℝ) → S) (U : Set (Fin n → ℝ)) (ho : IsOpen U)
      (hp : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, B) ∞ p U) (x : Fin n → ℝ) (hx : x ∈ U) :
      ContDiffAt ℝ ∞ (onPlot η p) x ∧ (ClosedTwo Ω → extDeriv (onPlot η p) x = 0) := by
    obtain ⟨σ,O,hO,ho',hσ,hfσ⟩ := sec (p x)
    let W := U ∩ p ⁻¹' O
    have hw : IsOpen W := hp.continuousOn.isOpen_inter_preimage ho hO
    have hwm : x ∈ W := ⟨hx,ho'⟩
    have hwσ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ,A) ∞ (σ ∘ p) W :=
      hσ.comp (hp.mono inter_subset_left) inter_subset_right
    have hg : onPlot η p =ᶠ[𝓝 x] onPlot Ω (σ ∘ p) := by
      filter_upwards [hw.mem_nhds hwm] with y hy
      have hσy := hσ.contMDiffAt (hO.mem_nhds hy.2)
      have he := (along_section hh hf hσy (hfσ.eventuallyEq_of_mem (hO.mem_nhds hy.2)) η).mp
        (congrArg (fun τ => val τ (σ (p y))) eq)
      have hpy := hp.contMDiffAt (ho.mem_nhds hy.1)
      change (val η (p y)).compContinuousLinearMap (D (Fin n → ℝ) B p y) =
        (val Ω (σ (p y))).compContinuousLinearMap (D (Fin n → ℝ) A (σ ∘ p) y)
      rw [← he]
      unfold D
      rw [mfderiv_comp y (hσy.mdifferentiableAt (by simp)) (hpy.mdifferentiableAt (by simp))]
      rfl
    rw [hg.extDeriv_eq]
    exact ⟨((hs _ _ hw hwσ).contDiffAt (hw.mem_nhds hwm)).congr_of_eventuallyEq hg,
      fun hc => hc _ _ hw hwσ x hwm⟩
  exact ⟨fun p U ho hp x hx => (loc p U ho hp x hx).1.contDiffWithinAt,
    fun hc => fun p U ho hp x hx => (loc p U ho hp x hx).2 hc⟩

theorem smooth_closed_of_pull {Ω : Subfibrations.TwoForm A X} {f : X → S}
    (hh : Horizontal B f Ω) (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (sec : LocalSections A B f) (hs : SmoothTwo Ω) (hc : ClosedTwo Ω)
    {η : Subfibrations.TwoForm B S} (eq : Ω = pullTwo A f η) :
    SmoothTwo η ∧ ClosedTwo η :=
  ⟨(regularity_of_pull hh hf sec hs eq).1, (regularity_of_pull hh hf sec hs eq).2 hc⟩

theorem unique_of_pull {Ω : Subfibrations.TwoForm A X} {f : X → S}
    (hh : Horizontal B f Ω) (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (sec : LocalSections A B f)
    {η ξ : Subfibrations.TwoForm B S} (hη : Ω = pullTwo A f η) (hξ : Ω = pullTwo A f ξ) :
    η = ξ := by
  funext s
  obtain ⟨σ,O,hO,ho,hσ,hfσ⟩ := sec s
  have e (τ : Subfibrations.TwoForm B S) (h : Ω = pullTwo A f τ) :
      val (pullTwo B σ Ω) s = val τ s :=
    (along_section hh hf (hσ.contMDiffAt (hO.mem_nhds ho))
      (hfσ.eventuallyEq_of_mem (hO.mem_nhds ho)) τ).mp
      (congrArg (fun α => val α (σ s)) h)
  exact (e η hη).symm.trans (e ξ hξ)

end NonlinearBKNMorphism.Coupling.Global

