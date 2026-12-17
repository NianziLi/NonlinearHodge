import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothQuotientAtlas

noncomputable section

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

/-- An analytic base in ordinary complex coordinates. -/
structure ComplexBase (B : Type*) [TopologicalSpace B] where
  dim : B → ℕ
  c : ∀ b, OpenPartialHomeomorph B (Coord (dim b))
  mem : ∀ b, b ∈ (c b).source
  change : ∀ b t x, x ∈ (c b).target → (c b).symm x ∈ (c t).source →
    DifferentiableAt ℂ ((c t) ∘ (c b).symm) x

variable {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]

namespace ComplexBase

def plots (C : ComplexBase B) : Plots B := fun P b =>
  Continuous b ∧ ∀ t i, b t ∈ (C.c i).source → ParamAt P (fun s => C.c i (b s)) t

theorem stable (C : ComplexBase B) : ParamStable C.plots := by
  intro P Q b k hb hk
  exact ⟨hb.1.comp hk.1,fun t i hi => ParamAt.precomp hk t (hb.2 (k t) i hi)⟩

theorem const (C : ComplexBase B) : Descent.Constants C.plots := by
  intro P b
  exact ⟨continuous_const,fun t i _ => ⟨fun _ => C.c i b,
    Eventually.of_forall fun _ => differentiableAt_const _,Eventually.of_forall fun _ => rfl⟩⟩

def Hol (M : ComplexBase U) (N : ComplexBase B) (φ : U → B) : Prop :=
  Continuous φ ∧ ∀ i j x, x ∈ (M.c i).target → φ ((M.c i).symm x) ∈ (N.c j).source →
    DifferentiableAt ℂ (fun z => N.c j (φ ((M.c i).symm z))) x

variable {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}

/-- The chart definition of holomorphy gives holomorphic base change for
families with arbitrary reduced analytic parameters. -/
theorem Hol.map (h : Hol M N φ) {P : Parameter} {b : P.Pts → U} (hb : M.plots P b) :
    N.plots P (fun t => φ (b t)) := by
  refine ⟨h.1.comp hb.1,?_⟩
  intro t j hj
  let i := b t
  have hi : b t ∈ (M.c i).source := M.mem i
  obtain ⟨g,hg,eg⟩ := hb.2 t i hi
  have h0 : g t.val = M.c i (b t) := eg.self_of_nhds
  have ht : g t.val ∈ (M.c i).target := h0.symm ▸ (M.c i).map_source hi
  have hx : φ ((M.c i).symm (g t.val)) ∈ (N.c j).source := by
    rw [h0,(M.c i).left_inv hi]
    exact hj
  have hc : ContinuousAt g t.val := hg.self_of_nhds.continuousAt
  have hf : ContinuousAt (fun z => φ ((M.c i).symm (g z))) t.val :=
    h.1.continuousAt.comp (((M.c i).symm.continuousAt ht).comp hc)
  let f := fun z => N.c j (φ ((M.c i).symm z))
  refine ⟨f ∘ g,?_,?_⟩
  · filter_upwards [hg,hc.eventually ((M.c i).open_target.eventually_mem ht),
      hf.eventually ((N.c j).open_source.eventually_mem hx)] with z hz hz' hz''
    exact (h.2 i j _ hz' hz'').comp z hz
  · filter_upwards [eg,(hb.1.continuousAt (x := t)).eventually
      ((M.c i).open_source.eventually_mem hi)] with z hz hz'
    change N.c j (φ ((M.c i).symm (g z.val))) = _
    rw [hz,(M.c i).left_inv hz']

end ComplexBase

/-- Relative coordinates for a family of curves. The parameter and curve
variable range over open sets in the product. The second coordinate of
each transition is jointly holomorphic in the two variables. -/
def RelativeCoordinates (N : ComplexBase B) {X : B → Type*}
    [∀ b, TopologicalSpace (X b)] {κ : Type*}
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ) : Prop :=
  (∀ b x, ∃ i, x ∈ (c b i).source) ∧
  (∀ i, IsOpen {p : B × ℂ | p.2 ∈ (c p.1 i).target}) ∧
  (∀ i j, IsOpen {p : B × ℂ | p.2 ∈ (c p.1 i).target ∧
    (c p.1 i).symm p.2 ∈ (c p.1 j).source}) ∧
  ∀ b i j (z : Coord (N.dim b) × ℂ),
    z.1 ∈ (N.c b).target →
    z.2 ∈ (c ((N.c b).symm z.1) i).target →
    (c ((N.c b).symm z.1) i).symm z.2 ∈ (c ((N.c b).symm z.1) j).source →
    DifferentiableAt ℂ (fun w : Coord (N.dim b) × ℂ =>
      c ((N.c b).symm w.1) j ((c ((N.c b).symm w.1) i).symm w.2)) z

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

private theorem overlap_mem {X Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Y ≃ₜ X) (c : κ → OpenPartialHomeomorph X ℂ) (i j : κ) (z : ℂ) :
    (markedCurveCharts a c i).symm z ∈ (markedCurveCharts a c j).source ↔
      (c i).symm z ∈ (c j).source := by
  change (a.symm ((c i).symm z) ∈ univ ∧
    a (a.symm ((c i).symm z)) ∈ (c j).source) ↔ _
  simp only [mem_univ,true_and,a.apply_symm_apply]

private theorem overlap_value {X Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Y ≃ₜ X) (c : κ → OpenPartialHomeomorph X ℂ) (i j : κ) (z : ℂ) :
    markedCurveCharts a c j ((markedCurveCharts a c i).symm z) = c j ((c i).symm z) := by
  change c j (a (a.symm ((c i).symm z))) = _
  rw [a.apply_symm_apply]

/-- Pullback coordinates are the original curve coordinates evaluated at
the new base point. The marking cancels in the transition functions. -/
theorem RelativeCoordinates.pullback {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}
    {X : B → Type*} [∀ b, TopologicalSpace (X b)]
    {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
    {κ : Type*} {c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ}
    (hc : RelativeCoordinates N c) (h : ComplexBase.Hol M N φ) (a : ∀ u, Y u ≃ₜ X (φ u)) :
    RelativeCoordinates M (fun u => markedCurveCharts (a u) (c (φ u))) := by
  have hf : Continuous (fun p : U × ℂ => (φ p.1,p.2)) :=
    (h.1.comp continuous_fst).prodMk continuous_snd
  refine ⟨?_,?_,?_,?_⟩
  · intro u x
    obtain ⟨i,hi⟩ := hc.1 (φ u) (a u x)
    exact ⟨i,mem_univ _,hi⟩
  · intro i
    simp only [markedCurveCharts_target]
    exact (hc.2.1 i).preimage hf
  · intro i j
    simp only [markedCurveCharts_target,overlap_mem]
    exact (hc.2.2.1 i j).preimage hf
  intro u i j z hz hi hj
  rw [markedCurveCharts_target] at hi
  rw [overlap_mem] at hj
  let b := φ ((M.c u).symm z.1)
  let g := fun p : Coord (M.dim u) × ℂ => (N.c b (φ ((M.c u).symm p.1)),p.2)
  have hb : φ ((M.c u).symm z.1) ∈ (N.c b).source := N.mem b
  have hg : DifferentiableAt ℂ g z :=
    ((h.2 u b z.1 hz hb).comp z differentiableAt_fst).prodMk differentiableAt_snd
  have hι : (N.c b).symm (g z).1 = φ ((M.c u).symm z.1) := (N.c b).left_inv hb
  have hfi : (g z).2 ∈ (c ((N.c b).symm (g z).1) i).target := by
    rw [hι]
    exact hi
  have hfj : (c ((N.c b).symm (g z).1) i).symm (g z).2 ∈
      (c ((N.c b).symm (g z).1) j).source := by
    rw [hι]
    exact hj
  have d := hc.2.2.2 b i j (g z) ((N.c b).map_source hb) hfi hfj
  apply (d.comp z hg).congr_of_eventuallyEq
  have hφ : ContinuousAt (fun p : Coord (M.dim u) × ℂ => φ ((M.c u).symm p.1)) z :=
    h.1.continuousAt.comp (((M.c u).symm.continuousAt hz).comp continuousAt_fst)
  filter_upwards [hφ.eventually ((N.c b).open_source.eventually_mem hb)] with w hw
  rw [overlap_value]
  exact congrArg (fun t : B => c t j ((c t i).symm w.2)) ((N.c b).left_inv hw).symm

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
