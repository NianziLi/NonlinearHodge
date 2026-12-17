import ComplexFiberBundle.Geometry.HodgeVariation.ChartProjectionData
import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticFamilyMap

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Δ : Type*} {A : Δ → Type*} {r : ∀ d, Plots (A d)}

private theorem component_image (hr : ∀ d, ParamStable (r d))
    (d : Δ) (U : Set (A d)) :
    PlotOpen (sumPlots r) (Sigma.mk d '' U) ↔ PlotOpen (r d) U := by
  have hj : Function.Injective (Sigma.mk (β := A) d) := by
    intro x y e
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2
  rw [sumPlots.open_iff hr]
  constructor
  · intro h
    simpa only [Set.preimage_image_eq _ hj] using h d
  · intro h k
    by_cases e : k = d
    · subst k
      rwa [Set.preimage_image_eq _ hj]
    · have he : Sigma.mk k ⁻¹' (Sigma.mk d '' U) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro y ⟨x,_,hx⟩
        exact e (congrArg Sigma.fst hx.symm)
      rw [he]
      exact fun _ _ _ => isOpen_empty

private def readComponent (d : Δ) (x : {y : Σ i, A i // y.1 = d}) : A d :=
  (x.property : x.val.1 = d) ▸ x.val.2

private theorem readComponent_eq (d : Δ) (x : {y : Σ i, A i // y.1 = d}) :
    Sigma.mk d (readComponent d x) = x.val := by
  rcases x with ⟨⟨i,b⟩,h⟩
  change i = d at h
  subst i
  rfl

private theorem component_saturated (hr : ∀ d, ParamStable (r d)) {d : Δ}
    (hl : Descent.Local (r d)) {P : Parameter} (q : P.Pts → A d)
    (hq : Saturated (sumPlots r) P (fun t => ⟨d,q t⟩)) :
    Saturated (r d) P q := by
  have h := Saturated.restrict (sumPlots.stable hr)
    (sumPlots.component_open (r := r) d) hq (fun _ => rfl)
  apply h.mapWith (fun _ => readComponent d)
  intro Q _ _ a ha
  apply (sumPlots.mk_iff hr hl Q _).mp
  simp only [readComponent_eq]
  exact ha

private theorem component_pin (P : Parameter) (W : Set P.Pts) (ho : IsOpen W) :
    ParamHol (paramPart P W ho) P (pin P W ho) ∧ IsOpenMap (pin P W ho) := by
  refine ⟨⟨?_,fun _ => ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),
    Eventually.of_forall (fun _ => rfl)⟩⟩,?_⟩
  · have h : Continuous (fun z : (paramPart P W ho).Pts => z.val) := continuous_subtype_val
    exact h.subtype_mk (fun z => (pin P W ho z).property)
  intro B hB
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp hB
  have hi : pin P W ho '' B = W ∩ (fun x : P.Pts => x.val) ⁻¹' O := by
    rw [← he]
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨y,hy,ey⟩ := t.property
      exact ⟨(show y = pin P W ho t from Subtype.ext ey) ▸ hy,ht⟩
    · intro hx
      exact ⟨⟨x.val,x,hx.1,rfl⟩,hx.2,rfl⟩
  rw [hi]
  exact ho.inter (hO.preimage continuous_subtype_val)

/-- A smooth quotient chart restricts to the selected bundle type without
changing its coordinate functions. -/
theorem component_chart (hr : ∀ d, ParamStable (r d)) (hl : ∀ d, Descent.Local (r d))
    (C : GeometricChart (sumPlots r)) (x : C.D.Pts) :
    ∃ (d : Δ) (B : GeometricChart (r d)) (b : B.D.Pts)
      (z : Coord C.D.dim → Coord B.D.dim),
      z x.val = b.val ∧ AnalyticAt ℂ z x.val ∧ Function.Bijective (fderiv ℂ z x.val) ∧
      ∀ᶠ t in 𝓝 x.val, z t ∈ B.D.region ∧
        coord C x t = Sigma.mk d (coord B b (z t)) := by
  let d := (C.c x).1
  let W : Set C.D.Pts := {y | (C.c y).1 = d}
  have ho : IsOpen W :=
    saturated_preimage_open (sumPlots.component_open (r := r) d) C.saturated
  let Q := paramPart C.D W ho
  let j := pin C.D W ho
  obtain ⟨hj,hj'⟩ := component_pin C.D W ho
  have hjm (t : Q.Pts) : j t ∈ W := by
    obtain ⟨y,hy,ey⟩ := t.property
    rwa [show j t = y from Subtype.ext ey.symm]
  let k (t : Q.Pts) := readComponent d ⟨C.c (j t),hjm t⟩
  have he (t : Q.Pts) : Sigma.mk d (k t) = C.c (j t) := readComponent_eq d _
  have hi : Function.Injective j := fun _ _ e => Subtype.ext (congrArg (fun v : C.D.Pts => v.val) e)
  have hq : IsOpen Q.region := C.openD.isOpenMap_subtype_val W ho
  have hsat : Saturated (r d) Q k := by
    apply component_saturated hr (hl d)
    simp only [he]
    exact Descent.stable _ _ _ _ _ C.saturated hj
  let B : GeometricChart (r d) := {
    D := Q
    c := k
    openD := hq
    inj := by
      intro u v huv
      apply hi
      apply C.inj
      rw [← he,← he,huv]
    open_iff := by
      intro U
      have ee : Sigma.mk d '' (k '' U) = C.c '' (j '' U) := by
        rw [Set.image_image,Set.image_image]
        exact congrArg (fun f => f '' U) (funext he)
      rw [← component_image hr,ee,C.open_iff]
      exact ⟨fun h => by have hc : Continuous j := hj.1; simpa only [Set.preimage_image_eq _ hi] using h.preimage hc,
        fun h => hj' _ h⟩
    read := by
      intro P a ha
      have hs := sumPlots.mk (hr d) ha (r := r)
      simp only [he] at hs
      have h := C.read P (fun t => j (a t)) hs
      exact ⟨(continuous_subtype_val.comp h.1).subtype_mk (fun t => (a t).property),h.2⟩
    descend := by
      intro P E _ _ _ u hu D l hL g hg
      apply hsat D g hg E (fun t y => u (l t) y)
      intro F m hm y hy
      exact hu F _ (ParamHol.comp hL hm) y hy }
  let b : Q.Pts := ⟨x.val,x,rfl,rfl⟩
  refine ⟨d,B,b,id,rfl,analyticAt_id,?_,?_⟩
  · change Function.Bijective (fderiv ℂ (@id (Coord C.D.dim)) x.val)
    rw [fderiv_id]
    exact Function.bijective_id
  filter_upwards [hq.eventually_mem b.property] with t ht
  refine ⟨ht,?_⟩
  change C.c (ret x t) = Sigma.mk d (k (ret b t))
  rw [he,show j (ret b t) = ret x t from Subtype.ext
    ((val_ret b ht).trans (val_ret x (show t ∈ C.D.region by
      obtain ⟨v,_,rfl⟩ := ht
      exact v.property)).symm)]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
