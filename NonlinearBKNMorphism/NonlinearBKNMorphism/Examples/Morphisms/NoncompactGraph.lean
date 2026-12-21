import NonlinearBKNMorphism.Examples.Morphisms.NoncompactFiberMetric
import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Correspondence.HorizontalForms

/-!
# Splittings and graph operators in Example 6.13

For the descended Weierstrass map we recover both metric connections
from the flat lifts and Higgs fields. The graph criterion can then be
applied pointwise without integrating on the noncompact source.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open Graphs.Hamiltonian Coupling Coupling.Global
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)
local notation "X" => Source q h₀ h₁
local notation "P" => sourceBundle q h₀ h₁
local notation "F" => descended q h₀ h₁
local notation "J" => sourceJ q h₀ h₁
local notation "θ" => sourceTensor q h₀ h₁
local notation "H" => sourceHorizontal q h₀ h₁

theorem source_anti (x : X) (a : ℂ) :
    ((H).anti J x a).val = ((0 : ℂ),Metric.U q a (chartAt (ℂ × ℂ) x x)) := by
  let p := chartAt (ℂ × ℂ) x x
  change (2 : ℝ)⁻¹ • ((a,(0 : ℂ)) + Metric.J q p (I * a,0)) = (0,Metric.U q a p)
  apply Prod.ext
  · simp [Metric.J,real_smul,← mul_assoc]
  · simp [Metric.J,Metric.vertical,Metric.U,Metric.H,Metric.rate,HarmonicMetric.RankOne.coeff,
      real_smul]
    apply Complex.ext <;> simp <;> ring

theorem target_anti (x : Target) (a : ℂ) :
    targetHorizontal.anti targetJ x a = 0 := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • ((a,(0 : ℂ)) + I • (I * a,(0 : ℂ))) = (0 : ℂ × ℂ)
  apply Prod.ext <;> simp [← mul_assoc]

theorem source_unshift (x : X) (a : ℂ) :
    ((H).unshift J θ).lift x a = (metricConnection q h₀ h₁).lift x a := by
  have h := (H).decomposition J θ x a
  rw [source_anti q h₀ h₁] at h
  exact add_right_cancel (add_right_cancel
    (h.symm.trans (total_lift q h₀ h₁ x a).symm))

theorem target_unshift (x : Target) (a : ℂ) :
    (targetHorizontal.unshift targetJ targetTensor).lift x a = productConnection.lift x a := by
  have h := targetHorizontal.decomposition targetJ targetTensor x a
  rw [target_anti] at h
  change _ = _ + 0 + 0 at h
  rw [add_zero,add_zero] at h
  exact h.symm


theorem source_induced (x : X) (a : RealT ℂ ℂ x) :
    (J).J x a = (Graphs.inducedJ P (metricConnection q h₀ h₁)).J x a := by
  refine Graphs.inducedJ_unique P (metricConnection q h₀ h₁) J ?_ x a
  intro z b
  let p := chartAt (ℂ × ℂ) z z
  change Metric.J q p (Metric.horizontal q p b) = Metric.horizontal q p (I*b)
  simp [Metric.J, Metric.horizontal, Metric.vertical]

theorem target_induced (x : Target) (a : RealT ℂ ℂ x) :
    targetJ.J x a = (Graphs.inducedJ targetBundle productConnection).J x a := by
  refine Graphs.inducedJ_unique targetBundle productConnection targetJ ?_ x a
  intro z b
  change I • (b,(0 : ℂ)) = (I * b,0)
  simp

/-- Product of the base metric and the vertical metric in unitary gauge. -/
private def unitaryHermitian (p : ℂ × ℂ) (L : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ))
    (hL : ∀ w, L w = Metric.J q p w) : Graphs.Hermitian _ L :=
  let d := fderiv ℝ (Metric.unitary q) p
  { form := LinearMap.mk₂ ℝ (fun v w : ℂ × ℂ => star v.1 * w.1 + star (d v) * d w)
      (by intros; simp [add_mul]; ring)
      (by intros; simp [real_smul]; ring)
      (by intros; simp [mul_add]; ring)
      (by intros; simp [real_smul]; ring)
    linear_I := by
      intro v w
      rw [hL]
      change star v.1 * (I * w.1) + star (d v) * d (Metric.J q p w) =
        I * (star v.1 * w.1 + star (d v) * d w)
      rw [show d (Metric.J q p w) = I * d w from Metric.gauge_identifies_J _ _ _]
      ring
    symm := by
      intro v w
      change star v.1 * w.1 + star (d v) * d w = star (star w.1 * v.1 + star (d w) * d v)
      simp [mul_comm]
    pos := by
      intro v hv
      change 0 < (star v.1 * v.1 + star (d v) * d v).re
      simp only [star_def, Complex.add_re, Complex.conj_mul', ← ofReal_pow, ofReal_re]
      by_cases h : v.1 = 0
      · have e : v = ((0 : ℂ),v.2) := Prod.ext h rfl
        have hs : v.2 ≠ 0 := fun hs => hv (Prod.ext h hs)
        have hn : d v ≠ 0 := by
          rw [e,show d _ = _ from Metric.unitary_deriv _ _ _,Metric.vertical_zero]
          exact smul_ne_zero (Metric.factor_pos q _).ne' hs
        positivity
      · positivity }

def sourceHermitian (x : X) : Graphs.Hermitian _ ((J).J x) :=
  unitaryHermitian q (chartAt (ℂ × ℂ) x x) ((J).J x) (fun _ => rfl)

/-- Its imaginary part is the sum of the pulled-back base area and the
closed coupling form on the quotient. -/
theorem sourceHermitian_im (x : X) (v w : ℂ × ℂ) :
    ((sourceHermitian q h₀ h₁ x).form v w).im =
      area (bundleD (B := ℂ) (V := ℂ) (P).f x v) (bundleD (B := ℂ) (V := ℂ) (P).f x w) +
        omega q h₀ h₁ x ![v,w] := by
  let p := chartAt (ℂ × ℂ) x x
  let d := fderiv ℝ (Metric.unitary q) p
  have h (z : ℂ × ℂ) : bundleD (B := ℂ) (V := ℂ) (P).f x z = z.1 :=
    projection_derivative q h₀ h₁ ℝ x z
  rw [h, h]
  change (star v.1 * w.1 + star (d v) * d w).im =
    area v.1 w.1 + Metric.omegaX q p ![v,w]
  have he : d ∘ ![v,w] = ![d v,d w] := by
    funext i
    fin_cases i <;> rfl
  rw [Metric.omegaX,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    he, Examples.Square.areaForm_apply]
  change (star v.1 * w.1 + star (d v) * d w).im =
    area v.1 w.1 + area (d v) (d w)
  simp [area]
  ring

/-- The graph Hilbert spaces are formed with the two actual fiber metrics. -/
def graphMetric : GraphMetric P targetBundle J where
  source := sourceHermitian q h₀ h₁
  first := fiberHermitian P (sourceFiberMetric q h₀ h₁)
  second := fiberHermitian targetBundle targetFiberMetric


section Frames

variable {E : Source q h₀ h₁ → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart (descended q h₀ h₁) (sourceJ q h₀ h₁) E n) [∀ x, (C.tangent x).HasOrthogonalProjection]

/-- The four components of the graph normal differential. -/
def graphNormal (x : X) (i : Fin n) : Components (E x) :=
  (C.coeff targetJ θ targetTensor H targetHorizontal x i).normal (C.tangent x)

theorem graphNormal_flat (x : X) (i : Fin n) : (graphNormal q h₀ h₁ C x i).IsFlat :=
  (C.flat_iff targetJ θ targetTensor H targetHorizontal (descended_fiberwise q h₀ h₁)).mp
    (descended_flat q h₀ h₁) x i

/-- Flatness forces equality of the two energies. -/
theorem graphNormal_energy (x : X) (i : Fin n) :
    let c := graphNormal q h₀ h₁ C x i
    c.energy = 0 ∧ c.prime = c.doublePrime ∧ c.conjugateEnergy = 4 * c.doublePrime := by
  have hf := graphNormal_flat q h₀ h₁ C x i
  exact ⟨Components.energy_zero_iff _ |>.mpr hf,hf.eq_energies,hf.conjugate_eq⟩

/-- Every base fiber contains a point with nonzero normal Higgs defect,
for any adapted complex frame. -/
theorem graphNormal_positive (s : Torus) :
    ∃ x : X, projection q h₀ h₁ x = s ∧ ∃ i, 0 < (graphNormal q h₀ h₁ C x i).doublePrime := by
  obtain ⟨x,hx,hn⟩ := tensor_obstruction q h₀ h₁ s
  refine ⟨x,hx,?_⟩
  by_contra! h
  let π := bundleD (B := ℂ) (V := ℂ) (P).f x
  let m := (targetTensor.theta ((F).map x) - ((F).dv x).comp ((θ).theta x)).comp π
  have hz (i : Fin n) : (F).thetaNormal θ targetTensor x (π (C.frame x i)) = 0 := by
    have hh := (Components.doublePrime_zero_iff (graphNormal q h₀ h₁ C x i)).mp
      (le_antisymm (h i) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact ((C.normal_higgs targetJ θ targetTensor H targetHorizontal x i).mp hh).2
  have ht (w : RealT ℂ ℂ x) : m w = (F).thetaNormal θ targetTensor x (π w) := rfl
  have hall : ⊤ ≤ LinearMap.ker m := by
    rw [← C.spans x]
    apply Submodule.span_le.mpr
    rintro y (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact LinearMap.mem_ker.mpr (hz i)
    · change m ((J).J x (C.frame x i)) = 0
      rw [ht, show π ((J).J x (C.frame x i)) = _ from (J).base _ _,
        (F).thetaNormal_linear θ targetTensor (descended_fiberwise q h₀ h₁), hz, map_zero]
  have ho : m ((H).lift x 1) = 0 := hall (Submodule.mem_top)
  rw [ht, show π ((H).lift x 1) = 1 from (H).base _ _] at ho
  exact hn (sub_eq_zero.mp ho).symm

end Frames


local notation "g₀" => graphMetric q h₀ h₁
local notation "hf₀" => descended_fiberwise q h₀ h₁
local notation "C₀" => Graphs.SmoothMorphism.unitaryChart F g₀ hf₀

/-- The two closed forms restrict to the chosen Hermitian metrics and their
orthogonal splittings agree with both graph lifts. -/
theorem product_restrictions : (F).ProductRestrictions targetJ θ targetTensor H
    targetHorizontal g₀ hf₀ (fun x => bilinear (val (omega q h₀ h₁) x))
      (fun z => bilinear (val targetForm z)) where
  first_alt := (source_induces q h₀ h₁).alternating
  second_alt := target_induces.alternating
  first_res x a b := ((source_induces q h₀ h₁).restricts x a b).trans
    (fiberHermitian_im P (sourceFiberMetric q h₀ h₁) x a b).symm
  second_res z a b := (target_induces.restricts z a b).trans
    (fiberHermitian_im targetBundle targetFiberMetric z a b).symm
  first_orth x i v := by
    rw [GraphChart.first_horizontal]
    let y := ((C₀).identify x).symm v
    change bilinear (val (omega q h₀ h₁) x) _ y.1.val +
      bilinear (val targetForm ((F).map x)) _ y.2.val = 0
    rw [source_unshift,target_unshift]
    erw [(source_induces q h₀ h₁).orthogonal _ _ y.1,
      target_induces.orthogonal _ _ y.2, add_zero]
  second_orth x i v := by
    rw [GraphChart.second_horizontal]
    let y := ((C₀).identify x).symm v
    change bilinear (val (omega q h₀ h₁) x) _ y.1.val +
      bilinear (val targetForm ((F).map x)) _ y.2.val = 0
    rw [source_unshift,target_unshift]
    erw [(source_induces q h₀ h₁).orthogonal _ _ y.1,
      target_induces.orthogonal _ _ y.2, add_zero]

theorem example_6_13_graph (s : Torus) :
    ∃ x : X, projection q h₀ h₁ x = s ∧ ∃ i,
      let c := graphNormal q h₀ h₁ C₀ x i
      c.energy = 0 ∧ 0 < c.doublePrime ∧ c.prime = c.doublePrime ∧
      c.conjugateEnergy = 4 * c.doublePrime := by
  obtain ⟨x,hx,i,hi⟩ := graphNormal_positive q h₀ h₁ C₀ s
  obtain ⟨he,hp,hc⟩ := graphNormal_energy q h₀ h₁ C₀ x i
  exact ⟨x,hx,i,he,hi,hp,hc⟩

end NonlinearBKNMorphism.GraphDegree.Noncompact
