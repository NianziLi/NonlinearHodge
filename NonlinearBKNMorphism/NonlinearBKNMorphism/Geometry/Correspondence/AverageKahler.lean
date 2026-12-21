import NonlinearBKNMorphism.Geometry.Correspondence.FlowAverage
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixReduction
import NonlinearBKNMorphism.Geometry.Subfibrations.ActionFlow
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Averaging Kähler tensors over the compact real form

The normalized Haar integral of the complex pairings is positive Hermitian.
Its imaginary part is the average of smooth closed pullback forms. In
holomorphic coordinates this gives both smoothness of the complex pairing
and the cyclic differential identity.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open Coupling Coupling.Global ProjectiveMonodromy SuspendedMetric
open scoped Manifold Topology ContDiff

attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "C" => (MatrixMetric.group m : Type)

/-- Normalized Haar measure on the stabilizer of the reference metric. -/
def compactHaar : Measure C := haarMeasure (⊤ : PositiveCompacts C)

instance compactHaar_probability : IsProbabilityMeasure m.compactHaar :=
  ⟨by simpa only [compactHaar,PositiveCompacts.coe_top] using
    (haarMeasure_self (K₀ := (⊤ : PositiveCompacts C)))⟩

instance compactHaar_isHaar : IsHaarMeasure m.compactHaar := by
  unfold compactHaar
  infer_instance

instance compactHaar_right : IsMulRightInvariant m.compactHaar := by
  constructor
  intro k
  exact isHaarMeasure_eq_of_isProbabilityMeasure (m.compactHaar.map (· * k)) m.compactHaar

theorem compact_translates :
    SmoothActionFamily L.G.Lie V (fun k : C => L.act k.val) :=
  matrix_translates L m.group.subtype (L.G.subgroup_coord_continuous m.group)

private def translate (g : Tensor L.Y) (k : C) : Tensor L.Y :=
  (pullAction L.Y (actionHol L)).smul k.val⁻¹ g

/-- The average uses forward pullbacks, with the same convention as
`SmoothActionFamily.average`. -/
def averaged (g : Tensor L.Y) : Tensor L.Y where
  eval x := ∫ k : C, (m.translate g k).eval x ∂m.compactHaar

variable {g : Tensor L.Y} (hg : Kahler L.Y g)

private theorem translate_apply (k : C) (y : Y) (u v : V) :
    (m.translate g k).eval (y,u,v) =
      g.eval (L.act k.val y,D V V (L.act k.val) y u,D V V (L.act k.val) y v) := by
  change g.eval (tangentPair L.Y ((k.val⁻¹)⁻¹) (y,u,v)) =
    g.eval (k.val • y,D V V (fun z : Y => k.val • z) y u,D V V (fun z : Y => k.val • z) y v)
  rw [inv_inv,action_real,action_real]
  rfl

include hg in
private theorem translate_pos (k : C) : PositiveHermitian L.Y (m.translate g k) :=
  positiveHermitian_pull L.Y (actionHol L) k.val⁻¹ g hg.toPositiveHermitian

include hg in
theorem averaged_integrable_im (y : Y) (u v : V) :
    Integrable (fun k : C =>
      (g.eval (L.act k.val y,D V V (L.act k.val) y u,D V V (L.act k.val) y v)).im)
      m.compactHaar := by
  have hi := m.compact_translates.integrable_at hg.smoothTwo m.compactHaar y
  apply ((ContinuousAlternatingMap.apply ℝ V ℝ ![u,v]).integrable_comp hi).congr
  filter_upwards with k
  exact val_pull (L.act k.val) hg.asTwoForm y u v

include hg in
private theorem translate_integrable (y : Y) (u v : V) :
    Integrable (fun k : C => (m.translate g k).eval (y,u,v)) m.compactHaar := by
  have hi (w : V) : Integrable (fun k : C => ((m.translate g k).eval (y,u,w)).im) m.compactHaar := by
    refine (m.averaged_integrable_im hg y u w).congr (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [translate_apply]
  have hr : Integrable (fun k : C => ((m.translate g k).eval (y,u,v)).re) m.compactHaar := by
    refine (hi (Complex.I • v)).congr (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [(m.translate_pos hg k).smul,Complex.I_mul_im]
  refine (hr.ofReal.add ((hi v).ofReal.mul_const Complex.I)).congr (Eventually.of_forall fun k => ?_)
  exact Complex.re_add_im _

include hg in
theorem averaged_im (y : Y) (u v : V) :
    ((m.averaged g).eval (y,u,v)).im = ∫ k : C,
      (g.eval (L.act k.val y,D V V (L.act k.val) y u,D V V (L.act k.val) y v)).im
      ∂m.compactHaar := by
  refine (Complex.imCLM.integral_comp_comm (m.translate_integrable hg y u v)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with k
  rw [translate_apply]
  rfl

include hg in
private theorem averaged_hermitian : PositiveHermitian L.Y (m.averaged g) where
  add y u v w := by
    unfold averaged
    dsimp only
    rw [← integral_add (m.translate_integrable hg y u v) (m.translate_integrable hg y u w)]
    exact integral_congr_ae (Eventually.of_forall fun k => (m.translate_pos hg k).add y u v w)
  smul c y u v := by
    unfold averaged
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun k => (m.translate_pos hg k).smul c y u v)
  hermitian y u v := by
    refine Eq.trans ?_ (integral_conj (μ := m.compactHaar)
      (f := fun k : C => (m.translate g k).eval (y,v,u)))
    exact integral_congr_ae (Eventually.of_forall fun k => (m.translate_pos hg k).hermitian y u v)
  positive y u hu := by
    let f (k : C) := ((m.translate g k).eval (y,u,u)).re
    have hf (k : C) : 0 < f k := (m.translate_pos hg k).positive y u hu
    have hi := m.translate_integrable hg y u u
    change 0 < Complex.reCLM (∫ k : C, (m.translate g k).eval (y,u,u) ∂m.compactHaar)
    rw [← Complex.reCLM.integral_comp_comm hi]
    apply (integral_pos_iff_support_of_nonneg (f := f) (fun k => (hf k).le)
      (Complex.reCLM.integrable_comp hi)).mpr
    have hs : Function.support f = Set.univ :=
      Set.eq_univ_of_forall fun k => (hf k).ne'
    rw [hs,measure_univ]
    exact zero_lt_one

private def avgForm (hg : Kahler L.Y g) : Subfibrations.TwoForm V Y :=
  SmoothActionFamily.average m.compactHaar (fun k : C => L.act k.val) hg.asTwoForm

private theorem avgForm_apply (y : Y) (u v : V) :
    val (m.avgForm hg) y ![u,v] = ((m.averaged g).eval (y,u,v)).im :=
  (m.compact_translates.average_apply hg.smoothTwo m.compactHaar y u v).trans
    (m.averaged_im hg y u v).symm

private theorem cyclic_of_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Coupling.TwoForm E} {x : E} (hd : DifferentiableAt ℝ A x)
    (hc : extDeriv A x = 0) (u v w : E) :
    fderiv ℝ (fun z => A z ![v,w]) x u +
    fderiv ℝ (fun z => A z ![w,u]) x v +
    fderiv ℝ (fun z => A z ![u,v]) x w = 0 := by
  let a := ![u,v,w]
  have h₀ : (0 : Fin 3).removeNth a = ![v,w] := by
    funext j
    fin_cases j <;> rfl
  have h₁ : (1 : Fin 3).removeNth a = ![u,w] := by
    funext j
    fin_cases j <;> rfl
  have h₂ : (2 : Fin 3).removeNth a = ![u,v] := by
    funext j
    fin_cases j <;> rfl
  have he : (fun z => A z ![u,w]) = -(fun z => A z ![w,u]) :=
    funext fun z => Coupling.swap_two (A z) _ _
  have h : extDeriv A x a = 0 := by rw [hc]; rfl
  rw [extDeriv_apply hd, Fin.sum_univ_three, h₀, h₁, h₂, he, fderiv_neg] at h
  simpa [a] using h

local notation "J" => 𝓘(ℂ,V)
local notation "R" => 𝓘(ℝ,V)

private theorem avg_plot {U : Set V} (ho : IsOpen U) {φ : V → Y}
    (hφ : MDifferentiableOn J J φ U) :
    ContDiffOn ℝ ∞ (plot (m.avgForm hg) φ) U ∧
    (∀ x ∈ U, extDeriv (plot (m.avgForm hg) φ) x = 0) ∧
    ∀ x ∈ U, ∀ u v, plot (m.avgForm hg) φ x ![u,v] =
      (coefficient L.Y (m.averaged g) φ u v x).im := by
  have hr : ContMDiffOn R R ∞ φ U :=
    Subfibrations.smoothOn_of_complex ho (Subfibrations.holomorphic_smoothOn ho hφ)
  have hs : Subfibrations.SmoothTwo (m.avgForm hg) :=
    m.compact_translates.average_smooth hg.smoothTwo m.compactHaar
  have hc : Subfibrations.ClosedTwo (m.avgForm hg) :=
    m.compact_translates.average_closed hg.smoothTwo m.compactHaar hg.closedTwo
  obtain ⟨hs',hc'⟩ := smooth_closed_plot hs hc ho hr
  refine ⟨hs',hc',?_⟩
  intro x hx u v
  have he (a : V) : D V V φ x a = (show V from mfderiv J J φ x a) :=
    Subfibrations.real_mfderiv_complex ((hφ x hx).mdifferentiableAt (ho.mem_nhds hx))
      ((hr.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)) a
  rw [plot_eval,m.avgForm_apply hg,he,he]
  rfl

include hg in
theorem averaged_kahler : Kahler L.Y (m.averaged g) where
  toPositiveHermitian := m.averaged_hermitian hg
  smooth {O} ho φ hφ u v := by
    obtain ⟨hs,_,he⟩ := m.avg_plot hg ho hφ
    let f (w : V) (x : V) := plot (m.avgForm hg) φ x ![u,w]
    have hf (w : V) : ContDiffOn ℝ ∞ (fun x => (f w x : ℂ)) O :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((ContinuousAlternatingMap.apply ℝ V ℝ ![u,w]).contDiff.comp_contDiffOn hs)
    apply ((hf (Complex.I • v)).add ((hf v).mul (contDiffOn_const (c := Complex.I)))).congr
    intro x hx
    have h : (coefficient L.Y (m.averaged g) φ u (Complex.I • v) x).im =
        (coefficient L.Y (m.averaged g) φ u v x).re := by
      let T : V →L[ℂ] V := mfderiv J J φ x
      change ((m.averaged g).eval (φ x,T u,T (Complex.I • v))).im = _
      rw [map_smul,(m.averaged_hermitian hg).smul,Complex.I_mul_im]
      rfl
    unfold f
    rw [he x hx,he x hx,h]
    exact (Complex.re_add_im _).symm
  closed ho φ hφ x hx u v w := by
    obtain ⟨hs,hc,he⟩ := m.avg_plot hg ho hφ
    have e (a b : V) :
        (fun z => (coefficient L.Y (m.averaged g) φ a b z).im) =ᶠ[𝓝 x]
          fun z => plot (m.avgForm hg) φ z ![a,b] :=
      (ho.eventually_mem hx).mono fun z hz => (he z hz a b).symm
    rw [(e v w).fderiv_eq,(e w u).fderiv_eq,(e u v).fderiv_eq]
    exact cyclic_of_closed ((hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
      (hc x hx) u v w

include hg in
theorem averaged_stabilizer : m.group ≤ stabilizer L (m.averaged g) := by
  intro a ha
  change a ∈ (stabilizer L (m.averaged g) : Set L.G.Points)
  rw [sameStabilizer]
  intro y u v
  let k : C := ⟨a,ha⟩
  let T := jac L.Y (fun z : Y => a • z) y
  have hi (w : V) :
      ((m.averaged g).eval (a • y,T u,T w)).im = ((m.averaged g).eval (y,u,w)).im := by
    have hmul (b c : C) : L.act (b*c).val = L.act b.val ∘ L.act c.val :=
      funext (mul_smul b.val c.val)
    have h := m.compact_translates.average_invariant hg.smoothTwo m.compactHaar
      hmul k y u w
    change val (m.avgForm hg) (a • y)
      ![D V V (fun z : Y => a • z) y u,D V V (fun z : Y => a • z) y w] =
      val (m.avgForm hg) y ![u,w] at h
    rw [avgForm_apply,avgForm_apply,action_real,action_real] at h
    exact h
  refine Complex.ext ?_ (hi v)
  have hr := hi (Complex.I • v)
  rw [map_smul,(m.averaged_hermitian hg).smul,(m.averaged_hermitian hg).smul,
    Complex.I_mul_im,Complex.I_mul_im] at hr
  exact hr

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
