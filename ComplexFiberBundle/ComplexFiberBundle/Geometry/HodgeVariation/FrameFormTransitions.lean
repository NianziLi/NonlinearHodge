import ComplexFiberBundle.Geometry.HodgeVariation.FrameReading
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicChartAction
import ComplexFiberBundle.Geometry.HodgeVariation.ReadingHiggsForm

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.FrameSelection

/-- On a vertical fiber the curve coordinate depends only on the curve
variable. Its one-variable differentiability follows by restricting the
given differentiable map to the line of constant group coordinate. -/
theorem vertical_curve_deriv {T : Parameter} {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {q : ModelPoint T Z}
    {r : ModelPoint T Z → ModelPoint T Z} {f : Coord T.dim × ℂ → ℂ}
    (hr : DifferentiableAt ℂ r q)
    (he : ∀ᶠ y in 𝓝 q, (r y).2.1 = f (y.1,y.2.1)) (w : ℂ × Z) :
    (fderiv ℂ r q (0,w)).2.1 = deriv (fun z => f (q.1,z)) q.2.1 * w.1 := by
  let F := fun z => f (q.1,z)
  let s : ℂ × Z → ModelPoint T Z := fun y => (q.1,y)
  have ds := (hasFDerivAt_const (𝕜 := ℂ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) q.2)
  have eq : (fun y : ℂ × Z => (r (s y)).2.1) =ᶠ[𝓝 q.2] F ∘ Prod.fst :=
    (show ContinuousAt s q.2 from ds.continuousAt).eventually he
  have h := (hr.hasFDerivAt.snd.fst).comp (f := s) q.2 ds
  have hF : DifferentiableAt ℂ F q.2.1 := by
    have hu : DifferentiableAt ℂ (fun z : ℂ => (z,q.2.2)) q.2.1 := by fun_prop
    have h₁ : DifferentiableAt ℂ (F ∘ Prod.fst) q.2 :=
      h.differentiableAt.congr_of_eventuallyEq eq.symm
    exact h₁.comp (f := fun z : ℂ => (z,q.2.2)) q.2.1 hu
  have h₂ := hF.hasFDerivAt.comp (f := Prod.fst) q.2 hasFDerivAt_fst
  have d := h.unique (h₂.congr_of_eventuallyEq eq)
  have e : (fderiv ℂ r q (0,w)).2.1 = fderiv ℂ F q.2.1 w.1 := DFunLike.congr_fun d w
  rw [e]
  change fderiv ℂ F q.2.1 w.1 = fderiv ℂ F q.2.1 1 * w.1
  rw [mul_comm]
  simpa only [smul_eq_mul,mul_one] using (fderiv ℂ F q.2.1).map_smul w.1 (1 : ℂ)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.FrameSelection
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

variable {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
open Marked

namespace FrameSelection
variable {X : FrameSelection T A D H c fr t₀} {i j : S} {k m : η}

variable [NormedAddCommGroup F] [NormedSpace ℂ F]
    (X : FrameSelection T A D H c fr t₀) (hg : ComplexSemisimple H e)
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hp : ∀ t, fixedPair (A t) H e F (u t)) (hc : Marking T D c) (hs : CurveHol T c)
    {r s : S} {l n : ι}





include hp hc hs in
/-- The same calculation applies to a genuine change of charts and
to the right translation by an arbitrary fixed group element. -/
theorem fixed_action (g : G) (f : Coord T.dim × E → Coord T.dim × E)
    {p : Coord T.dim × E} (h₁ : p ∈ (X.chart hg r i l k).source) (h₂ : f p ∈ (X.chart hg s j n m).source)
    (cont : ContinuousAt f p)
    (he : ∀ᶠ y in 𝓝 p, (f y).1 = y.1 ∧
      ((A t₀).c n).symm (f y).2 = (A t₀).R g (((A t₀).c l).symm y.2)) :
    let C := X.patch hg hf r i l k
    let D' := X.patch hg hf s j n m
    DifferentiableAt ℂ (C.transition D' f) (C.c p) ∧
      C.Preserves D' f p (adjointAt H e g⁻¹) := by
  intro C D'
  have ht := (X.chart hg r i l k).map_source h₁
  have hi := ((X.chart hg r i l k).symm.continuousAt ht).tendsto
  rw [(X.chart hg r i l k).left_inv h₁] at hi
  have cont' : ContinuousAt (f ∘ (X.chart hg r i l k).symm) ((X.chart hg r i l k) p) := by
    have h : ContinuousAt f ((X.chart hg r i l k).symm ((X.chart hg r i l k) p)) := by rw [(X.chart hg r i l k).left_inv h₁]; exact cont
    exact h.comp ((X.chart hg r i l k).symm.continuousAt ht)
  have htarget : (f ∘ (X.chart hg r i l k).symm) ((X.chart hg r i l k) p) ∈ (X.chart hg s j n m).source := by
    simpa only [Function.comp_apply,(X.chart hg r i l k).left_inv h₁] using h₂
  let d := fun y => (X.chart hg s j n m) (f ((X.chart hg r i l k).symm y))
  have ha : ∀ᶠ y in 𝓝 ((X.chart hg r i l k) p), X.Align i j k m y (d y) g :=
    X.align_germ hg (q := id) (x := (X.chart hg r i l k) p) (g := fun _ => g)
      continuousAt_id cont' ht htarget (hi.eventually he)
  have hG : GroupHolAt H (fun _ : ModelPoint T Z => g) ((X.chart hg r i l k) p) := by
    refine ⟨continuousAt_const,fun t _ => ?_⟩
    change DifferentiableAt ℂ (fun _ : ModelPoint T Z => H.c t g) _
    exact differentiableAt_const _
  have hd : DifferentiableAt ℂ d ((X.chart hg r i l k) p) :=
    align_hol hg hf hs (q := id) differentiableAt_id hG ha
  refine ⟨hd,?_⟩
  intro w
  obtain ⟨h₀,p',a,b⟩ := ha.self_of_nhds
  have hv := vertical_curve_deriv (f := curveTransition t₀ c (X.J i) (X.J j))
    hd (ha.mono fun _ h => h.curve) w
  have hh := a.form b h₀ hg hp hf hc hs w (fderiv ℂ d ((X.chart hg r i l k) p) (0,w)).2 hv
  have eq : d ((X.chart hg r i l k) p) = (X.chart hg s j n m) (f p) := by simp only [d,(X.chart hg r i l k).left_inv h₁]
  rw [eq] at hh
  exact hh

include hp hc hs in
theorem overlap {p : Coord T.dim × E} (h₁ : p ∈ (X.chart hg r i l k).source)
    (hreal : ((A t₀).c l).symm p.2 ∈ ((A t₀).c n).source)
    (h₂ : Raw.realChange (A t₀) l n p ∈ (X.chart hg s j n m).source) :
    let C := X.patch hg hf r i l k
    let D' := X.patch hg hf s j n m
    DifferentiableAt ℂ (C.transition D' (Raw.realChange (A t₀) l n)) (C.c p) ∧
      C.Preserves D' (Raw.realChange (A t₀) l n) p (ContinuousLinearMap.id ℂ Z) := by
  have ht := (X.coordinate hg r i l k p h₁).1.2
  have cont := (Raw.realChange_deriv (p := p) ht hreal).1.continuousAt
  have ch : ContinuousAt (fun y : Coord T.dim × E => ((A t₀).c l).symm y.2) p :=
    (((A t₀).c l).symm.continuousAt ht).comp (f := Prod.snd) (x := p) continuousAt_snd
  have h := X.fixed_action hg hf hp hc hs 1 (Raw.realChange (A t₀) l n)
    (r := r) (s := s) (i := i) (j := j) (k := k) (m := m) h₁ h₂ cont (by
      filter_upwards [ch.eventually (((A t₀).c n).open_source.eventually_mem hreal)] with y hy
      exact ⟨rfl,(((A t₀).c n).left_inv hy).trans ((X.Y.pr t₀).unit _).symm⟩)
  simpa only [inv_one,hg.adjoint_unit] using h

include hp hc hs in
theorem translate (g : G) {p : Coord T.dim × E} (h₁ : p ∈ (X.chart hg r i l k).source)
    (h₂ : p ∈ (X.chart hg s j ((A t₀).tr l g) m).source) :
    (X.patch hg hf r i l k).Preserves (X.patch hg hf s j ((A t₀).tr l g) m) id p
      (adjointAt H e g⁻¹) := by
  have ht := (X.coordinate hg r i l k p h₁).1.2
  exact (X.fixed_action hg hf hp hc hs g id (r := r) (s := s) (i := i) (j := j)
    (l := l) (n := (A t₀).tr l g) (k := k) (m := m) h₁ h₂ continuousAt_id (by
      filter_upwards [(continuousAt_snd (p := p)).eventually
        (((A t₀).c l).open_target.eventually_mem ht)] with y hy
      exact ⟨rfl,(A t₀).tr_inv l g _ hy⟩)).2

end FrameSelection

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
