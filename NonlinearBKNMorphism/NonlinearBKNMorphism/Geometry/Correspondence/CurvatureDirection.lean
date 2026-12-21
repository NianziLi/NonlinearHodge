import NonlinearBKNMorphism.Geometry.Coupling.ChartCurvature
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Detecting zero curvature on local functions

On each adapted chart fields act on a space of vector valued test
functions containing the vertical coordinate. A lift acts by a base
Wirtinger derivative plus a vertical derivative. Evaluating commutators
on the coordinate recovers both mixed coefficients of §4. The family of
charts must separate brackets, not arbitrary fields: constant horizontal
directions commute on the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle Linearization

universe u v w z

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The action on local functions is a representation. The coordinate
function and its evaluations may be different on different charts. -/
structure FieldChart (B F : Type u) (L : Type v) (E : Type w)
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup E] [Module ℂ E] where
  act : L →ₗ⁅ℂ⁆ Module.End ℂ E
  value : E →ₗ[ℂ] B × F → F
  coord : E
  domain : Set (B × F)
  coordinate : ∀ t ∈ domain, value coord t = t.2

namespace FieldChart

variable {B F : Type u} {L : Type v} {E : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup E] [Module ℂ E]
    (c : FieldChart B F L E)

def coeff (a : L) : B × F → F := c.value (c.act a c.coord)

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [NormedSpace ℝ F] in
theorem coeff_add (a b : L) : c.coeff (a+b) = c.coeff a + c.coeff b := by
  simp [coeff]

/-- The vertical contribution in either type of lift. -/
def verticalTerm (a : L) (f : E) (t : B × F) :=
  fderiv ℂ (fun y => c.value f (t.1,y)) t.2 (c.coeff a t)

def Vertical (a : L) : Prop :=
  ∀ f t, t ∈ c.domain → c.value (c.act a f) t = c.verticalTerm a f t

def Lift (p : Bool) (v : B) (a : L) : Prop :=
  ∀ f t, t ∈ c.domain → c.value (c.act a f) t =
    delta p (fun s => c.value f (s,t.2)) t.1 v + c.verticalTerm a f t

theorem lift_add {a b : L} {p : Bool} {v : B}
    (ha : c.Lift p v a) (hb : c.Vertical b) : c.Lift p v (a+b) := by
  intro f t ht
  rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, ha f t ht, hb f t ht]
  simp only [verticalTerm, coeff_add, Pi.add_apply, map_add, add_assoc]

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [NormedSpace ℝ F] in
/-- The coefficient of the bracket is determined by the actions on
a single test function. -/
theorem coeff_lie (a b : L) (t : B × F) :
    c.coeff ⁅a,b⁆ t =
      c.value (c.act a (c.act b c.coord)) t - c.value (c.act b (c.act a c.coord)) t := by
  rw [coeff, LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, map_sub, Pi.sub_apply]

theorem coeff_curvature {a b : L} {v w : B} {p q : Bool}
    (ha : c.Lift p v a) (hb : c.Lift q w b) (t : B × F) (ht : t ∈ c.domain) :
    c.coeff ⁅a,b⁆ t = chartCurvature p q (c.coeff a) (c.coeff b) t v w := by
  rw [coeff_lie, ha _ _ ht, hb _ _ ht]
  simp only [verticalTerm, chartCurvature, fieldBracket, coeff, Prod.mk.eta]
  abel

theorem coeff_pseudo {u b : L} {w : B}
    (hu : c.Vertical u) (hb : c.Lift false w b) (t : B × F) (ht : t ∈ c.domain) :
    c.coeff ⁅u,b⁆ t = mixedPseudo (c.coeff b) (c.coeff u) t w := by
  rw [coeff_lie, hu _ _ ht, hb _ _ ht]
  simp only [verticalTerm, mixedPseudo, fieldBracket, coeff, Prod.mk.eta]
  abel

end FieldChart

/-- A collection of adapted coordinates over a common base chart.
The joint action detects fields of zero symbol. The horizontal symbol has abelian image
because the fields project to constant fields in these coordinates. -/
structure FieldAtlas (B F : Type u) (L : Type v) (E : Type w) (ι : Type z)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup E] [Module ℂ E] where
  patch : ι → FieldChart B F L E
  functions : ∀ i f, (∀ t ∈ (patch i).domain, (patch i).value f t = 0) → f = 0
  symbol : L → B × B
  faithful : ∀ a, symbol a = 0 → (∀ i, (patch i).act a = 0) → a = 0
  abelian : ∀ a b : L, symbol ⁅a,b⁆ = 0
  action : ∀ i a f t, t ∈ (patch i).domain →
    (patch i).value ((patch i).act a f) t =
      delta true (fun s => (patch i).value f (s,t.2)) t.1 (symbol a).1 +
      delta false (fun s => (patch i).value f (s,t.2)) t.1 (symbol a).2 +
      (patch i).verticalTerm a f t

namespace FieldAtlas

variable {B F : Type u} {L : Type v} {E : Type w} {ι : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup E] [Module ℂ E]
    (c : FieldAtlas B F L E ι)

private theorem zero_direction (p : Bool) (f : B → F) (t : B) : delta p f t 0 = 0 := by
  cases p <;> simp [delta, splitC, coeff10, coeff01]

theorem vertical {a : L} (ha : c.symbol a = 0) (i : ι) : (c.patch i).Vertical a := by
  intro f t ht
  rw [c.action i a f t ht, ha]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_direction, zero_add]

theorem lift10 {a : L} {v : B} (ha : c.symbol a = (v,0)) (i : ι) :
    (c.patch i).Lift true v a := by
  intro f t ht
  rw [c.action i a f t ht, ha]
  simp only [zero_direction, add_zero]

theorem lift01 {a : L} {v : B} (ha : c.symbol a = (0,v)) (i : ι) :
    (c.patch i).Lift false v a := by
  intro f t ht
  rw [c.action i a f t ht, ha]
  simp only [zero_direction, zero_add]

theorem separates (a b : L)
    (h : ∀ i t, t ∈ (c.patch i).domain → (c.patch i).coeff ⁅a,b⁆ t = 0) : ⁅a,b⁆ = 0 := by
  apply c.faithful _ (c.abelian a b)
  intro i
  apply LinearMap.ext
  intro f
  apply c.functions i
  intro t ht
  rw [c.vertical (c.abelian a b) i f t ht, FieldChart.verticalTerm, h i t ht, map_zero]

/-- Only the mixed components are needed for this argument. -/
def MixedFlat (a b u z : L) (v w : B) : Prop :=
  ∀ i t, t ∈ (c.patch i).domain →
    chartCurvature true false ((c.patch i).coeff a + (c.patch i).coeff u)
      ((c.patch i).coeff b + (c.patch i).coeff z) t v w = 0

def MixedHiggs (b u : L) (w : B) : Prop :=
  ∀ i t, t ∈ (c.patch i).domain →
    mixedPseudo ((c.patch i).coeff b) ((c.patch i).coeff u) t w = 0

theorem bracket_flat {a b u z : L} {v w : B}
    (ha : ∀ i, (c.patch i).Lift true v a) (hb : ∀ i, (c.patch i).Lift false w b)
    (hu : ∀ i, (c.patch i).Vertical u) (hz : ∀ i, (c.patch i).Vertical z)
    (hf : c.MixedFlat a b u z v w) : ⁅a+u,b+z⁆ = 0 := by
  apply c.separates
  intro i t ht
  rw [(c.patch i).coeff_curvature ((c.patch i).lift_add (ha i) (hu i))
    ((c.patch i).lift_add (hb i) (hz i)) t ht, FieldChart.coeff_add, FieldChart.coeff_add]
  exact hf i t ht

theorem bracket_higgs {b u : L} {w : B}
    (hu : ∀ i, (c.patch i).Vertical u) (hb : ∀ i, (c.patch i).Lift false w b)
    (hg : c.MixedHiggs b u w) : ⁅u,b⁆ = 0 := by
  apply c.separates
  intro i t ht
  rw [(c.patch i).coeff_pseudo (hu i) (hb i) t ht]
  exact hg i t ht

end FieldAtlas
end NonlinearBKNMorphism.Coupling
