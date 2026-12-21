import NonlinearBKNMorphism.Analysis.ChernLu.NormalPullback
import NonlinearBKNMorphism.Analysis.ChernLu.NormalCharts

/-!
# Regularity and horizontality of the suspension form

The fiber form descends through the given local products. Local
holomorphicity and the smooth and closed plot tests are proved for
the descended form.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate
universe u v w

section Smooth

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]

theorem smooth_of_germ {f : M → N} {x : M}
    (h : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f y) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := by
  let _ := FiniteDimensional.completeSpace ℂ F
  let e := chartAt E x
  let d := chartAt F (f x)
  have ht := near_center (B := E) x
  have hc := h.self_of_nhds.continuousAt
  have hg : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ (d ∘ f ∘ e.symm) z := by
    filter_upwards [in_target (B := E) x, ht.eventually h,
      (hc.tendsto.comp ht).eventually
        (d.open_source.eventually_mem (mem_chart_source F (f x)))] with z hz hf hy
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((chart_hol (f x) hy).comp z (hf.comp z (symm_hol x hz)))
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hg
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ (d ∘ f ∘ e.symm) U from
      fun z hz => (show DifferentiableAt ℂ _ _ from hu hz).differentiableWithinAt)
  have sm : ContDiffAt ℂ ∞ (d ∘ f ∘ e.symm) (e x) := (ha _ hx).contDiffAt
  exact contMDiffAt_iff.mpr ⟨hc, (sm.restrict_scalars ℝ).contDiffWithinAt⟩

end Smooth

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

variable (H : RealConnection B V f) (C : A.Charts B V) (hH : A.Parallel H)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] [ContinuousConstSMul Γ P.carrier]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include H C in
theorem read_over_sheet (p : P.carrier) (x : X) (hx : f x = A.π p) :
    ∀ᶠ z in 𝓝 x, ∃ q, f z = A.π q ∧ A.read p =ᶠ[𝓝 z] A.read q := by
  have ht (q : P.carrier) : Tendsto (C.branch q) (𝓝 (A.π q)) (𝓝 q) := by
    simpa only [C.center] using (C.local_inverse q).continuousAt.tendsto
  have hf (z : X) (r : P.carrier) (hz : f z = A.π r) :
      Tendsto f (𝓝 z) (𝓝 (A.π r)) := hz ▸ H.smoothProjection.continuous.continuousAt.tendsto
  filter_upwards [((ht p).comp (hf x p hx)).eventually (A.inverse p).eventually_nhds,
    (hf x p hx).eventually (C.right p)] with z hp hh
  let q := C.branch p (f z)
  have hq : f z = A.π q := hh.symm
  refine ⟨q,hq,?_⟩
  have h := (ht q).comp (hf z q hq)
  filter_upwards [h.eventually hp,h.eventually (A.inverse q),
    (hf z q hq).eventually (C.right q)] with w h₁ h₂ hw
  let r := C.branch q (f w)
  let y := A.read r w
  have he : A.display r y = w := A.display_read r w hw.symm
  rw [← he]
  exact (h₁ y).trans (h₂ y).symm

omit [ContinuousConstSMul Γ P.carrier] [IsManifold 𝓘(ℂ,B) 1 S] in
include H C in
theorem read_smooth (p : P.carrier) (x : X) (hx : f x = A.π p) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,Y.model) ∞ (A.read p) z := by
  have h : ∀ᶠ z in 𝓝 x,
      MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) z := by
    filter_upwards [read_over_sheet A H C p x hx] with z hz
    obtain ⟨q,eq,hq⟩ := hz
    exact (read_hol A C q z eq).congr_of_eventuallyEq hq
  exact h.eventually_nhds.mono fun _ hz => smooth_of_germ hz

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include H C hη hi in
theorem total_local (p : P.carrier) (x : X) (hx : f x = A.π p) :
    ∀ᶠ z in 𝓝 x, totalForm A η (B := B) (V := V) z = Subfibrations.pullTwo (B × V) (A.read p) η z := by
  filter_upwards [read_over_sheet A H C p x hx] with z hz
  obtain ⟨q,eq,hq⟩ := hz
  change val (totalForm A η (B := B) (V := V)) z = val (Subfibrations.pullTwo (B × V) (A.read p) η) z
  apply two_ext
  intro v w
  refine (totalForm_read A H C η hη hi q z eq v w).trans ?_
  refine Eq.trans ?_ (val_pull (A.read p) η z v w).symm
  have he : D (B × V) Y.model (A.read p) z = D (B × V) Y.model (A.read q) z :=
    hq.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,Y.model))
  rw [he, hq.self_of_nhds]

omit [IsManifold 𝓘(ℂ,B) 1 S] in
include H C hη hi in
theorem local_plot {n : ℕ} (a : (Fin n → ℝ) → X) (x : Fin n → ℝ)
    (ha : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,B × V) ∞ a z) :
    ∃ (b : (Fin n → ℝ) → Y.carrier) (U : Set (Fin n → ℝ)),
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Y.model) ∞ b U ∧
      Subfibrations.onPlot (totalForm A η (B := B) (V := V)) a =ᶠ[𝓝 x]
        Subfibrations.onPlot η b := by
  obtain ⟨p,hp⟩ := A.onto (f (a x))
  have ht := ha.self_of_nhds.continuousAt.tendsto
  have hs := ht.eventually (read_smooth A H C p (a x) hp.symm)
  have he := ht.eventually (total_local A H C η hη hi p (a x) hp.symm)
  have hb : ∀ᶠ z in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Y.model) ∞ (A.read p ∘ a) z := by
    filter_upwards [ha,hs] with z ha' hs'
    exact hs'.comp z ha'
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hb
  refine ⟨A.read p ∘ a, U,ho,hx,fun z hz =>
    (show ContMDiffAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Y.model) ∞ (A.read p ∘ a) z from hU hz).contMDiffWithinAt,?_⟩
  filter_upwards [ha,hs,he] with z ha' hs' he'
  unfold Subfibrations.onPlot
  rw [Subfibrations.pullTwo, he']
  unfold Subfibrations.pullTwo
  rw [mfderiv_comp z (hs'.mdifferentiableAt (by simp)) (ha'.mdifferentiableAt (by simp))]
  rfl

omit [IsManifold 𝓘(ℂ,B) 1 S] in
include H C hη hi in
theorem total_smooth : Subfibrations.SmoothTwo (totalForm A η (B := B) (V := V)) := by
  intro n a U ho ha x hx
  have h := (ho.eventually_mem hx).mono fun y hy => ha.contMDiffAt (ho.mem_nhds hy)
  obtain ⟨b,W,hW,hx',hb,he⟩ := local_plot A H C η hη hi a x h
  exact (((hη.1 b W hW hb).contDiffAt (hW.mem_nhds hx')).congr_of_eventuallyEq he).contDiffWithinAt

omit [IsManifold 𝓘(ℂ,B) 1 S] in
include H C hη hi in
theorem total_closed (hd : Subfibrations.ClosedTwo η) :
    Subfibrations.ClosedTwo (totalForm A η (B := B) (V := V)) := by
  intro n a U ho ha x hx
  have h := (ho.eventually_mem hx).mono fun y hy => ha.contMDiffAt (ho.mem_nhds hy)
  obtain ⟨b,W,hW,hx',hb,he⟩ := local_plot A H C η hη hi a x h
  rw [he.extDeriv_eq]
  exact hd b W hW hb x hx'

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include H C hη hi in
theorem total_type : Subfibrations.TypeEleven (baseComplex (B × V) X)
    (totalForm A η (B := B) (V := V)) := by
  intro x v w
  change B × V at v w
  obtain ⟨p,h⟩ := A.onto (f x)
  let L : B × V →L[ℂ] Y.model := mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) x
  have he (v) : D (B × V) Y.model (A.read p) x v = L v :=
    real_derivative (read_hol A C p x h.symm) _
  change val (totalForm A η (B := B) (V := V)) x ![I • (show B × V from v),
    I • (show B × V from w)] = val (totalForm A η (B := B) (V := V)) x ![v,w]
  rw [totalForm_read A H C η hη hi p x h.symm, totalForm_read A H C η hη hi p x h.symm,
    he, he, he, he, map_smul L, map_smul L]
  exact hη.2.1 (A.read p x) (L v) (L w)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include C hH hη hi in
theorem total_horizontal (x : X) (b : B) (v : B × V) :
    val (totalForm A η (B := B) (V := V)) x ![H.lift x b,v] = 0 := by
  obtain ⟨p,h⟩ := A.onto (f x)
  obtain ⟨w,rfl⟩ := A.projection_surjective C p b
  refine (totalForm_read A H C η hη hi p x h.symm _ _).trans ?_
  erw [real_derivative (read_hol A C p x h.symm), A.read_horizontal H C hH p x h.symm w]
  change Graphs.Hamiltonian.bilinear (val η (A.read p x)) 0 _ = 0
  rw [map_zero]
  rfl

private theorem real_of_hol {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x := by
  let g := chartAt F (f x) ∘ f ∘ (chartAt E x).symm
  let p := chartAt E x x
  have hw : DifferentiableWithinAt ℂ g (Set.range (id : E → E)) p :=
    hf.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  rw [mdifferentiableAt_iff]
  refine ⟨hf.continuousAt,?_⟩
  change DifferentiableWithinAt ℝ g (Set.range (id : E → E)) p
  rw [Set.range_id, differentiableWithinAt_univ]
  exact hw.restrictScalars ℝ

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] [ContinuousConstSMul Γ P.carrier]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include H C in
theorem read_injective_vertical (p : P.carrier) (x : X) (hx : f x = A.π p)
    (v : B × V) (hv : D (B × V) B f x v = 0)
    (h₀ : D (B × V) Y.model (A.read p) x v = 0) : v = 0 := by
  have ht : Tendsto (C.branch p) (𝓝 (A.π p)) (𝓝 p) := by
    simpa only [C.center] using (C.local_inverse p).continuousAt.tendsto
  have hf : Tendsto f (𝓝 x) (𝓝 (A.π p)) := hx ▸ H.smoothProjection.continuous.continuousAt.tendsto
  let t := fun w : X => (C.branch p (f w), A.read p w)
  let e := Function.uncurry A.display
  have he : e ∘ t =ᶠ[𝓝 x] id := by
    filter_upwards [(ht.comp hf).eventually (A.inverse p), hf.eventually (C.right p)]
      with z h₁ hz
    let r := C.branch p (f z)
    let y := A.read r z
    have h : A.display r y = z := A.display_read r z hz.symm
    have hy : A.read p z = y := (congrArg (A.read p) h.symm).trans (h₁ y)
    change A.display r (A.read p z) = z
    rw [hy, h]
  have h₁ := real_of_hol (C.local_inverse p)
  rw [← hx] at h₁
  have h₂ := real_of_hol (read_hol A C p x hx)
  have h₃ := H.smoothProjection.mdifferentiable (by simp) x
  let I₁ := 𝓘(ℝ,B × V)
  let I₂ := 𝓘(ℝ,P.model).prod 𝓘(ℝ,Y.model)
  have h₄ : MDifferentiableAt I₂ I₁ e (t x) :=
    by
      let g : P.model × Y.model → B × V := chartAt (B × V) (e (t x)) ∘ e ∘ (chartAt (ModelProd P.model Y.model) (t x)).symm
      let z : P.model × Y.model := chartAt (ModelProd P.model Y.model) (t x) (t x)
      have hw : DifferentiableWithinAt ℂ g (Set.range (id : P.model × Y.model → P.model × Y.model)) z :=
        (C.product (t x)).differentiableWithinAt_writtenInExtChartAt
      rw [Set.range_id, differentiableWithinAt_univ] at hw
      rw [mdifferentiableAt_iff]
      refine ⟨(C.product (t x)).continuousAt,?_⟩
      change DifferentiableWithinAt ℝ g (Set.range (id : P.model × Y.model → P.model × Y.model)) z
      rw [Set.range_id, differentiableWithinAt_univ]
      exact hw.restrictScalars ℝ
  have h : MDifferentiableAt I₁ I₂ t x := (h₁.comp x h₃).prodMk h₂
  have hz : mfderiv I₁ I₂ t x v = 0 := by
    erw [mfderiv_prodMk (h₁.comp x h₃) h₂, mfderiv_comp x h₁ h₃]
    change (D B P.model (C.branch p) (f x) (D (B × V) B f x v),
      D (B × V) Y.model (A.read p) x v) = (0,0)
    rw [hv,h₀,map_zero]
  have hd := he.mfderiv_eq (I := I₁) (I' := I₁)
  rw [mfderiv_comp _ h₄ h, mfderiv_id] at hd
  have hh : mfderiv I₂ I₁ e (t x) (mfderiv I₁ I₂ t x v) = v := DFunLike.congr_fun hd v
  rw [hz,map_zero] at hh
  exact hh.symm

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include H C hη hi in
theorem total_vertical_pos (x : X) (v : B × V) (hv : D (B × V) B f x v = 0) (h₀ : v ≠ 0) :
    0 < val (totalForm A η (B := B) (V := V)) x ![v,I • v] := by
  obtain ⟨p,h⟩ := A.onto (f x)
  let L : B × V →L[ℂ] Y.model := mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) x
  have he (v) : D (B × V) Y.model (A.read p) x v = L v :=
    real_derivative (read_hol A C p x h.symm) _
  have hn : L v ≠ 0 := fun e => h₀ (read_injective_vertical A H C p x h.symm v hv ((he v).trans e))
  rw [totalForm_read A H C η hη hi p x h.symm, he, he, map_smul L]
  exact hη.2.2 ⟨A.read p x,L v⟩ hn

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include C hη hi in
/-- The parallelism condition is equivalent to the horizontal lift
being in the kernel of the canonically descended two-form. -/
theorem parallel_iff_kernel :
    A.Parallel H ↔ ∀ x (b : B) (v : B × V),
      val (totalForm A η (B := B) (V := V)) x ![H.lift x b,v] = 0 := by
  refine ⟨fun hp => total_horizontal A H C hp η hη hi,?_⟩
  intro hk p y v
  let F := fun q => A.display q y
  let x := F p
  let b : B := mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v
  let r : B × V := mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B × V) F p v
  let w : B × V := r - (show B × V from H.lift x b)
  have hx : f x = A.π p := A.projects p y
  have hf : MDifferentiableAt 𝓘(ℂ,P.model) 𝓘(ℂ,B × V) F p :=
    (C.product (p,y)).comp (f := fun q => (q,y)) p
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hp : D (B × V) B f x r = b := by
    have he : f ∘ F = A.π := funext fun q => A.projects q y
    have h := mfderiv_comp p (f := F) (H.smoothProjection.mdifferentiable (by simp) x)
      (real_of_hol hf)
    rw [he] at h
    refine Eq.trans ?_ (real_derivative (C.projection p) v)
    rw [show r = D P.model (B × V) F p v from (real_derivative hf v).symm]
    exact (DFunLike.congr_fun h v).symm
  have hv : D (B × V) B f x w = 0 := by
    change D (B × V) B f x (r - (show B × V from H.lift x b)) = _
    rw [map_sub, hp]
    exact sub_eq_zero.mpr (H.right x b).symm
  have hr : D (B × V) Y.model (A.read p) x r = 0 := by
    have he : A.read p ∘ F =ᶠ[𝓝 p] (fun _ => y) :=
      (A.inverse p).mono fun _ h => h y
    have h := he.mfderiv_eq (I := 𝓘(ℂ,P.model)) (I' := 𝓘(ℂ,Y.model))
    rw [mfderiv_comp p (f := F) (read_hol A C p x hx) hf, mfderiv_const] at h
    rw [real_derivative (read_hol A C p x hx)]
    exact DFunLike.congr_fun h v
  have hn : val (totalForm A η (B := B) (V := V)) x ![r,I • w] = 0 := by
    rw [totalForm_read A H C η hη hi p x hx, hr]
    change Graphs.Hamiltonian.bilinear (val η (A.read p x)) 0 _ = 0
    rw [map_zero]
    rfl
  have hz : w = 0 := by
    by_contra h₀
    have ht := total_vertical_pos A H C η hη hi x w hv h₀
    let m := Graphs.Hamiltonian.bilinear (val (totalForm A η (B := B) (V := V)) x)
    change 0 < m (r - (show B × V from H.lift x b)) (I • w) at ht
    have h₁ : m r (I • w) = 0 := hn
    have h₂ : m (H.lift x b) (I • w) = 0 := hk x b _
    rw [map_sub, LinearMap.sub_apply, h₁,h₂,sub_zero] at ht
    exact lt_irrefl _ ht
  exact sub_eq_zero.mp hz

end NonlinearBKNMorphism.ChernLu.Normal

