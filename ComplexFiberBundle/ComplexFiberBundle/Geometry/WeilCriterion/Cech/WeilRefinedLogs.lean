import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCriterion

/-! # Descending the splitting of logarithms from a refinement

On a coarse disc use the derivative of each fine primitive translated
by the transition logarithm. These local one-forms agree even when the
fine pieces have disconnected intersections. Integration is only needed
on the original discs.
-/

noncomputable section

open Filter TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

open Remak

local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι κ : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : κ → Opens S} {J : κ → κ → S → ℂ →L[ℂ] ℂ}

namespace Remak.CurveFrames

variable (e : CurveFrames O J) {s : S} {i : κ}

/-- It suffices for the potential to be holomorphic near the given point. -/
theorem hol_D_of_eventually {f : S → ℂ} (hi : s ∈ O i)
    (hf : ∀ᶠ x in 𝓝 s, MDifferentiableAt IC IC f x) :
    MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] ℂ) (e.D i f) s := by
  have ht := (e.chart i).map_source (e.mem hi)
  have cont := (e.chart i).continuousOn_symm.continuousAt ((e.chart i).open_target.mem_nhds ht)
  have hnear : ∀ᶠ x in 𝓝 ((e.chart i).symm (e.chart i s)), MDifferentiableAt IC IC f x := by
    rwa [(e.chart i).left_inv (e.mem hi)]
  have near : ∀ᶠ z in 𝓝 (e.chart i s), DifferentiableAt ℂ (f ∘ (e.chart i).symm) z := by
    filter_upwards [(e.chart i).open_target.mem_nhds ht, cont.eventually hnear] with z hz h
    exact mdifferentiableAt_iff_differentiableAt.mp
      (h.comp z ((e.invHol i).mdifferentiableAt ((e.chart i).open_target.mem_nhds hz)))
  exact (MultiComplexRegularity.differentiableAt_jacobian near).mdifferentiableAt.comp _
    ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))

private theorem D_difference {f g l : S → ℂ} {b : ℂ} (hi : s ∈ O i)
    (hf : MDifferentiableAt IC IC f s) (hg : MDifferentiableAt IC IC g s)
    (h : ∀ᶠ x in 𝓝 s, l x = g x - f x + b) :
    e.D i l s = e.D i g s - e.D i f s := by
  have ht := (e.chart i).map_source (e.mem hi)
  have cont := (e.chart i).continuousOn_symm.continuousAt ((e.chart i).open_target.mem_nhds ht)
  have hnear : ∀ᶠ x in 𝓝 ((e.chart i).symm (e.chart i s)), l x = g x - f x + b := by
    rwa [(e.chart i).left_inv (e.mem hi)]
  have hd := ((e.in_chart hi hg).hasFDerivAt.sub (e.in_chart hi hf).hasFDerivAt).add_const b
  exact (hd.congr_of_eventuallyEq (f₁ := l ∘ (e.chart i).symm) (cont.eventually hnear)).fderiv

end Remak.CurveFrames

namespace LineTransitionLogs

variable (A : LineTransitionLogs (E := ℂ) O)

private theorem D_log_add (e : CurveFrames O J) {i a b c : κ} {s : S}
    (hi : s ∈ O i) (ha : s ∈ O a) (hb : s ∈ O b) (hc : s ∈ O c) :
    e.D i (A.log a b) s + e.D i (A.log b c) s = e.D i (A.log a c) s := by
  have hol (m n : κ) (hm : s ∈ O m) (hn : s ∈ O n) :=
    (A.holomorphic m n).mdifferentiableAt
      (((O m).isOpen.inter (O n).isOpen).mem_nhds ⟨hm,hn⟩)
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.add_apply, e.D_eq_mfderiv hi (hol a b ha hb),
    e.D_eq_mfderiv hi (hol b c hb hc), e.D_eq_mfderiv hi (hol a c ha hc)]
  exact DFunLike.congr_fun (A.logarithmicDerivative_cocycle a b c ha hb hc)
    (mfderiv IC IC (e.chart i).symm (e.chart i s) v)

attribute [local instance] characterCoefficientModule characterCoefficientTower

variable [Fintype κ]

/-- A splitting of logarithms modulo constants on a refinement gives
a splitting on the original disc cover. -/
theorem splitLogs_of_refinement (F : CurveCover O J) {V : ι → Opens S}
    (r : ι → κ) (sub : ∀ i, V i ≤ O (r i)) (covers : ∀ s, ∃ i, s ∈ V i)
    (h : ∃ (f : ι → S → ℂ) (b : ι → ι → ℂ), (∀ i, MDifferentiableOn IC IC (f i) (V i)) ∧
      ∀ i j s, s ∈ V i → s ∈ V j → A.log (r i) (r j) s = f j s - f i s + b i j) :
    A.SplitLogs := by
  obtain ⟨f,b,hf,hb⟩ := h
  let e := F.frames
  choose u hu using covers
  let a := fun i j s => e.D i (f j) s + e.D i (A.log (r j) i) s
  have holF (j : ι) (s : S) (hj : s ∈ V j) :=
    (hf j).mdifferentiableAt ((V j).isOpen.mem_nhds hj)
  have holL (j : ι) (i : κ) (s : S) (hj : s ∈ V j) (hi : s ∈ O i) :=
    (A.holomorphic (r j) i).mdifferentiableAt
      (((O (r j)).isOpen.inter (O i).isOpen).mem_nhds ⟨sub j hj,hi⟩)
  have agree (i : κ) (j k : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ V j) (hk : s ∈ V k) :
      a i j s = a i k s := by
    have eq := A.D_log_add e hi (sub j hj) (sub k hk) hi
    have dh := e.D_difference (l := A.log (r j) (r k)) (b := b j k) hi (holF j s hj)
      (holF k s hk) (by
        filter_upwards [(V j).isOpen.mem_nhds hj, (V k).isOpen.mem_nhds hk] with x hx hy
        exact hb j k x hx hy)
    dsimp only [a]
    rw [← eq, dh]
    abel
  let coeff := fun i s => a i (u s) s
  have hol (i : κ) (s : S) (hi : s ∈ O i) :
      MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] ℂ) (coeff i) s := by
    have h₁ := e.hol_D_of_eventually (f := f (u s)) hi (by
      filter_upwards [(V (u s)).isOpen.mem_nhds (hu s)] with x hx
      exact holF _ x hx)
    have h₂ := e.hol_D_of_eventually (f := A.log (r (u s)) i) hi (by
      filter_upwards [(V (u s)).isOpen.mem_nhds (hu s), (O i).isOpen.mem_nhds hi] with x hx hy
      exact holL _ i x hx hy)
    apply (h₁.add h₂).congr_of_eventuallyEq
    filter_upwards [(V (u s)).isOpen.mem_nhds (hu s), (O i).isOpen.mem_nhds hi] with x hx hy
    exact agree i (u x) (u s) x hy (hu x) hx
  refine A.splitLogs_of_forms (g := A.transition)
    (shift := fun i j s v => e.D i (A.log i j) s v) e F.discs F.pair
    (fun _ _ _ _ _ _ => rfl)
    ⟨coeff, fun i s hi => (hol i s hi).mdifferentiableWithinAt, ?_⟩
  intro i j s hi hj v
  dsimp only [coeff, a]
  rw [characterCoefficient_of, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    e.D_change hi hj (holF _ s (hu s)), e.D_change hi hj (holL _ j s (hu s) hj),
    ← A.D_log_add e hi (sub (u s) (hu s)) hi hj, ContinuousLinearMap.add_apply, add_assoc]

theorem chernExact_of_refinement (F : CurveCover O J) {V : ι → Opens S}
    (r : ι → κ) (sub : ∀ i, V i ≤ O (r i)) (covers : ∀ s, ∃ i, s ∈ V i)
    (h : ∃ (f : ι → S → ℂ) (b : ι → ι → ℂ), (∀ i, MDifferentiableOn IC IC (f i) (V i)) ∧
      ∀ i j s, s ∈ V i → s ∈ V j → A.log (r i) (r j) s = f j s - f i s + b i j) :
    A.ChernExact :=
  A.chernExact_of_splitLogs (A.splitLogs_of_refinement F r sub covers h)

end LineTransitionLogs

end NonlinearHodge.PaperGeometry.Weil
