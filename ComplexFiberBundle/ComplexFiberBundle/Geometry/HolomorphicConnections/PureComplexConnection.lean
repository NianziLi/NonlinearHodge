import ComplexFiberBundle.Geometry.HolomorphicConnections.InducedPureConnection
import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeHolomorphicAffineSpace
import ComplexFiberBundle.Geometry.HolomorphicConnections.ComplexConnections
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

noncomputable section

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry
open scoped Manifold ContDiff Topology

namespace NzLean.DifferentialGeometry.Definition213

/- Li–Sheng, arXiv:2602.13838v3, §2, Connections, Definition 2.13,
   line 583, HolTangentSeq_eq and ConjTangentSeq_eq.

   We use the complex fiber bundles and horizontal lifts of Lemma 2.14.
   The Dolbeault operator induces its antiholomorphic tangent by inverse
   image under the vertical quotient, as in Proposition 2.6. Both pure
   components are smooth right inverses of the restricted differential.

   The immediate parent application is Lemma 2.14. The geometry of
   arbitrary curve families, the moduli spaces and the nonabelian Hodge
   comparison for Theorem 1.16 (= 6.32) remain separate problems. -/

universe v

section Linear

variable {E : Type v} [AddCommGroup E]

private lemma zeroBar : barV (0 : CVec E) = 0 := by
  simpa only [sub_self] using barV_sub (0 : CVec E) 0

private lemma zeroBarIff (z : CVec E) : barV z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h' := congrArg barV h
    rw [barV_barV, zeroBar] at h'
    exact h'
  · rintro rfl
    exact zeroBar

private lemma vecAdd (u a w b : E) :
    vec u a + vec w b = vec (u + w) (a + b) := by
  apply vec_ext
  · rw [vr_add]
    rfl
  · rw [vi_add]
    rfl

variable [Module ℝ E]

private lemma scaleBar (a : ℂ) (z : CVec E) :
    barV (a • z) = (⟨a.re, -a.im⟩ : ℂ) • barV z := by
  rw [show z = vec (vr z) (vi z) by apply vec_ext <;> rfl]
  apply vec_ext
  · change a.re • vr z - a.im • vi z =
      a.re • vr z - (-a.im) • (-vi z)
    rw [neg_smul, smul_neg, neg_neg]
  · change -(a.re • vi z + a.im • vr z) =
      a.re • (-vi z) + (-a.im) • vr z
    rw [smul_neg, neg_smul]
    abel

/-- Conjugation in the complexification of a real tangent space. -/
def conjugateSpace (W : Submodule ℂ (CVec E)) : Submodule ℂ (CVec E) where
  carrier := {z | barV z ∈ W}
  zero_mem' := by
    change barV (0 : CVec E) ∈ W
    rw [zeroBar]
    exact W.zero_mem
  add_mem' := by
    intro z w hz hw
    change barV (z + w) ∈ W
    have e : barV (z + w) = barV z + barV w := by
      apply sub_eq_iff_eq_add.mp
      rw [← barV_sub, show z + w - w = z by abel]
    rw [e]
    exact W.add_mem hz hw
  smul_mem' := by
    intro a z hz
    change barV (a • z) ∈ W
    rw [scaleBar]
    exact W.smul_mem _ hz

private lemma vecReal (t : ℝ) (u a : E) :
    (t : ℂ) • vec u a = vec (t • u) (t • a) := by
  change vec (t • u - (0 : ℝ) • a) (t • a + (0 : ℝ) • u) = _
  simp only [zero_smul, sub_zero, add_zero]

private lemma vecI (u a : E) :
    Complex.I • vec u a = vec (-a) u := by
  change vec ((0 : ℝ) • u - (1 : ℝ) • a)
    ((0 : ℝ) • a + (1 : ℝ) • u) = _
  simp only [zero_smul, one_smul, zero_sub, zero_add]

private lemma realPartMap {F : Type v} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (z : CVec E) : vr (cMap L z) = L (vr z) := by
  rw [show z = vec (vr z) (vi z) by apply vec_ext <;> rfl]
  rfl

private lemma halfSum (u : E) : (2 : ℝ)⁻¹ • (u + u) = u := by
  have h : u + u = (2 : ℝ) • u := by rw [two_smul]
  rw [h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma recoverCoordinate {W : Type*} [AddCommGroup W] [Module ℂ W]
    {a b g : W} (h : (2 : ℂ)⁻¹ • (a + Complex.I • b) = g) :
    b = Complex.I • (a - (2 : ℂ) • g) := by
  rw [← h, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    show a - (a + Complex.I • b) = -(Complex.I • b) by abel,
    smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

end Linear

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)

/-- The underlying smooth bundle has a common nonempty typical fiber.
The trivializations cover entire inverse images of base opens and are
smooth in both directions in product coordinates. The vertical complex
structure acts on the kernel of the actual bundle differential. -/
theorem bundleGeometry :
    ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ f ∧
    IsManifold 𝓘(ℝ, V) ∞ Y ∧ Nonempty Y ∧
    (∀ (x : X) (k : (proj G x).ker), G.J x (G.J x k) = -k) ∧
    Function.Surjective f ∧
    ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      s ∈ U ∧ IsOpen U ∧ e.source = f ⁻¹' U ∧
      e.target = U ×ˢ (Set.univ : Set Y) ∧
      (∀ x ∈ e.source, (e x).1 = f x) ∧
      (∀ (t : S) (y : Y),
        ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
          (fun x : X => ((chartAt B t) ((e x).1), (chartAt V y) ((e x).2)))
          {x : X | x ∈ e.source ∧ (e x).1 ∈ (chartAt B t).source ∧
            (e x).2 ∈ (chartAt V y).source}) ∧
      ∀ (t : S) (y : Y),
        ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
          (fun w : B × V => e.symm ((chartAt B t).symm w.1, (chartAt V y).symm w.2))
          {w : B × V | w.1 ∈ (chartAt B t).target ∧ w.2 ∈ (chartAt V y).target ∧
            ((chartAt B t).symm w.1, (chartAt V y).symm w.2) ∈ e.target} := by
  refine ⟨G.smooth, G.fiber_manifold, G.fiber_nonempty, G.square, ?_, ?_⟩
  · intro s
    obtain ⟨U, e, hs, h⟩ := G.trivializations s
    obtain ⟨y⟩ := G.fiber_nonempty
    have ht : (s, y) ∈ e.target := by
      rw [h.target_eq]
      exact ⟨hs, Set.mem_univ y⟩
    refine ⟨e.symm (s, y), ?_⟩
    exact (h.over_base _ (e.map_target ht)).symm.trans
      (congrArg (fun p : S × Y => p.1) (e.right_inv ht))
  · intro s
    obtain ⟨U, e, hs, h⟩ := G.trivializations s
    exact ⟨U, e, hs, h.open_base, h.source_eq, h.target_eq, h.over_base,
      h.forward_smooth, h.inverse_smooth⟩

/-- Every point lies in a smooth adapted chart with holomorphic base
coordinates and fiber coordinates satisfying the vertical Cauchy–Riemann
equation. Thus the coordinate tests below cover the whole total space. -/
theorem adaptedChartAt (p : X) :
    ∃ c : Coord G, p ∈ c.total.source ∧
      ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c.total c.total.source ∧
      ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c.total.symm c.total.target ∧
      ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ c.base c.base.source ∧
      ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, B) ∞ c.base.symm c.base.target ∧
      (∀ s ∈ c.base.source, Function.Bijective (baseD c.base s)) ∧
      (∀ x ∈ c.total.source, f x ∈ c.base.source) ∧
      (∀ x ∈ c.total.source, (c.total x).1 = c.base (f x)) ∧
      ∀ x ∈ c.total.source, ∀ k : (proj G x).ker,
        fiberD c.total x (G.J x k).val = Complex.I • fiberD c.total x k.val := by
  obtain ⟨c, hc⟩ := G.cover p
  exact ⟨c, hc, c.total_smooth, c.total_inverse, c.base_holomorphic,
    c.base_inverse, c.base_regular, c.lies_over, c.projection, c.fiber_holomorphic⟩

/-- The differential is the manifold derivative of f. The complexification
represents (u + i w)/2 by vec u w, with the two indicated base inclusions. -/
theorem actualDifferentials (c : Coord G) (x : X)
    (u w : RealT B V x) (b : B) :
    proj G x u = mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f x u ∧
    fiberD c.total x u = mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, V)
      (fun y : X => (c.total y).2) x u ∧
    baseD c.base (f x) b = mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B) c.base (f x) b ∧
    cMap (proj G x) (vec u w) = vec (proj G x u) (proj G x w) ∧
    barV (vec u w) = vec u (-w) ∧
    incl10 b = vec b (-(Complex.I • b)) ∧
    incl01 b = vec b (Complex.I • b) ∧
    readCoord (fiberD c.total x) (vec u w) =
      (2 : ℂ)⁻¹ • (fiberD c.total x u + Complex.I • fiberD c.total x w) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The exact smoothness test used by the imported connection types.
The input vector is expressed in the nonsingular base coordinate frame. -/
theorem smoothBlock_iff (a : (x : X) → B → CVec (RealT B V x)) :
    SmoothBlock G a ↔
      ∀ c : Coord G, ∃ g : (B × V) × B → V,
        ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
        ∀ x ∈ c.total.source, ∀ b : B,
          readCoord (fiberD c.total x) (a x b) =
            g (c.total x, baseD c.base (f x) b) := Iff.rfl

/-- Smoothness gives actual coefficient functions near every point. -/
theorem smoothBlock_at (a : (x : X) → B → CVec (RealT B V x))
    (ha : SmoothBlock G a) (p : X) :
    ∃ c : Coord G, p ∈ c.total.source ∧ ∃ g : (B × V) × B → V,
      ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
      ∀ x ∈ c.total.source, ∀ b : B,
        readCoord (fiberD c.total x) (a x b) =
          g (c.total x, baseD c.base (f x) b) := by
  obtain ⟨c, hc⟩ := G.cover p
  exact ⟨c, hc, (smoothBlock_iff G a).mp ha c⟩

section OperatorDomain

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections

/-- The ambient fields of Lemma 2.18 have precisely the required vertical
quotient as codomain. -/
theorem dbarField_domain :
    AffineRH218.DbarField G =
      ((x : X) → B →ₛₗ[starRingEnd ℂ] (CVec (RealT B V x) ⧸ vertical01 G x)) :=
  rfl

/-- Conjugate-linear maps on B are complex-linear maps on the actual
conjugate base tangent of PaperGeometry. Both conversions are inverse. -/
def dbarFieldEquiv : AffineRH218.DbarField G ≃
    ((x : X) → Conj B →ₗ[ℂ] (CVec (RealT B V x) ⧸ vertical01 G x)) where
  toFun a x :=
    { toFun := fun w => a x (ofConj w)
      map_add' := fun u w => map_add (a x) (ofConj u) (ofConj w)
      map_smul' := by
        intro c w
        change a x (ofConj (F := B) (c • w)) = c • a x (ofConj w)
        rw [ofConj_smul, map_smulₛₗ]
        change star (star c) • a x (ofConj w) = c • a x (ofConj w)
        rw [star_star] }
  invFun l x :=
    { toFun := fun b => l x (toConj b)
      map_add' := fun b c => map_add (l x) (toConj b) (toConj c)
      map_smul' := by
        intro c b
        change l x (toConj (F := B) (c • b)) =
          starRingEnd ℂ c • l x (toConj b)
        rw [toConj_smul, map_smul] }
  left_inv a := by
    funext x
    apply LinearMap.ext
    intro b
    rfl
  right_inv l := by
    funext x
    apply LinearMap.ext
    intro w
    rfl

theorem dbarFieldEquiv_apply (a : AffineRH218.DbarField G) (x : X) (b : B) :
    dbarFieldEquiv G a x (toConj b) = a x b := rfl

end OperatorDomain

/-- The preceding definition of a Dolbeault operator in §2. Its quotient
values lift the antiholomorphic base inputs. Smoothness is tested on the
surviving vertical coordinate of every representative. No integrability
of the induced almost complex structure is imposed. -/
structure DBar where
  base_manifold : IsManifold 𝓘(ℂ, B) ∞ S
  total_manifold : IsManifold 𝓘(ℝ, B × V) ∞ X
  op : AffineRH218.DbarField G
  representatives : ∀ (x : X) (b : B), ∃ z : CVec (RealT B V x),
    (vertical01 G x).mkQ z = op x b ∧ cMap (proj G x) z = incl01 b
  coefficients : ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    ∀ x ∈ c.total.source, ∀ b : B, ∀ z : CVec (RealT B V x),
      (vertical01 G x).mkQ z = op x b →
      readCoord (fiberD c.total x) z = g (c.total x, baseD c.base (f x) b)

section Geometry

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]

/-- The coordinate description above gives exactly the imported
Dolbeault operators. The equivalence of the two base frames is the
quotientFrame_iff lemma of Lemma 2.18. -/
theorem isDbar_iff_operator
    (a : (x : X) → B →ₛₗ[starRingEnd ℂ] (CVec (RealT B V x) ⧸ vertical01 G x)) :
    AffineRH218.IsDbar G a ↔ ∃ d : DBar G, d.op = a := by
  constructor
  · intro h
    refine ⟨⟨inferInstance, inferInstance, a, ?_, ?_⟩, rfl⟩
    · intro x b
      obtain ⟨z, hp, hq⟩ := h.1 x b
      exact ⟨z, hq, hp⟩
    · intro c
      obtain ⟨g, hg, he⟩ := h.2 c
      exact ⟨g, hg, (AffineRH218.quotientFrame_iff (G := G) c
        (fun x b => a x b) g).mpr he⟩
  · rintro ⟨d, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x b
      obtain ⟨z, hq, hp⟩ := d.representatives x b
      exact ⟨z, hp, hq⟩
    · intro c
      obtain ⟨g, hg, he⟩ := d.coefficients c
      exact ⟨g, hg, (AffineRH218.quotientFrame_iff (G := G) c
        (fun x b => d.op x b) g).mp he⟩

end Geometry

/-- Smooth complex-linear lifts on the holomorphic base tangent. -/
abbrev Connection10 := {p : Lift10 G // IsLift10 G p}

/-- Smooth complex-linear lifts on the conjugate base tangent. -/
abbrev Connection01 := {q : Lift01 G // IsLift01 G q}

/-- The two independent restrictions of a complex connection. -/
abbrev ComplexConnection := Connection10 G × Connection01 G

section ConnectionDomain

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections

/-- Expansion of the imported (1,0)-connection predicate on all linear
lifts. It requires the complexified differential equation and smoothness
of each of the two vertical coordinate blocks. -/
theorem isLift10_iff (p : (x : X) → B →ₗ[ℂ] CVec (RealT B V x)) :
    IsLift10 G p ↔
      (∀ (x : X) (b : B), cMap (proj G x) (p x b) = incl10 b) ∧
      SmoothBlock G (fun x b => p x b) ∧
      SmoothBlock G (fun x b => barV (p x b)) := Iff.rfl

/-- Expansion of the imported (0,1)-connection predicate. The projection
equation holds on every conjugate tangent vector. Its two smooth blocks
are parametrized by the underlying vectors of B. -/
theorem isLift01_iff (q : (x : X) → Conj B →ₗ[ℂ] CVec (RealT B V x)) :
    IsLift01 G q ↔
      (∀ (x : X) (w : Conj B), cMap (proj G x) (q x w) = incl01 (ofConj w)) ∧
      SmoothBlock G (fun x b => q x (toConj b)) ∧
      SmoothBlock G (fun x b => barV (q x (toConj b))) := by
  constructor
  · intro h
    exact ⟨fun x w => h.1 x (ofConj w), h.2⟩
  · intro h
    exact ⟨fun x b => h.1 x (toConj b), h.2⟩

/-- In particular each actual input connection satisfies its right
inverse equation, independently of any purity condition. -/
theorem connection_projections (n : ComplexConnection G) :
    (∀ (x : X) (b : B), cMap (proj G x) (n.1.val x b) = incl10 b) ∧
    (∀ (x : X) (w : Conj B), cMap (proj G x) (n.2.val x w) = incl01 (ofConj w)) :=
  ⟨((isLift10_iff G n.1.val).mp n.1.property).1,
    ((isLift01_iff G n.2.val).mp n.2.property).1⟩

end ConnectionDomain

variable {G}

/-- The inverse image of the Dolbeault range under the quotient by the
antiholomorphic relative tangent, as in Proposition 2.6. -/
def tangent01 (d : DBar G) (x : X) : Submodule ℂ (CVec (RealT B V x)) :=
  (LinearMap.range (dbarFieldEquiv G d.op x)).comap (vertical01 G x).mkQ

/-- The induced holomorphic tangent TX is the conjugate distribution. -/
def tangent10 (d : DBar G) (x : X) : Submodule ℂ (CVec (RealT B V x)) :=
  conjugateSpace (tangent01 d x)

section Range

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections

theorem mem_tangent01 (d : DBar G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ tangent01 d x ↔ ∃ b : B, (vertical01 G x).mkQ z = d.op x b := by
  change (vertical01 G x).mkQ z ∈ LinearMap.range (dbarFieldEquiv G d.op x) ↔ _
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨ofConj w, hw.symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨toConj b, hb.symm⟩

end Range

/-- The projection equation is independent of the representative because
the vertical antiholomorphic subspace is killed by the differential. -/
theorem representative_projects (d : DBar G) (x : X) (b : B)
    (z : CVec (RealT B V x)) (hz : (vertical01 G x).mkQ z = d.op x b) :
    cMap (proj G x) z = incl01 b := by
  obtain ⟨w, hw, hp⟩ := d.representatives x b
  have hv : z - w ∈ vertical01 G x :=
    (quotient_eq_iff (vertical01 G x) z w).mp (hz.trans hw.symm)
  have h := vertical_killed (proj G x) (G.J x) (G.square x) (z - w) hv
  rw [map_sub, sub_eq_zero] at h
  exact h.trans hp

lemma tangent_value (d : DBar G) (x : X) (z : CVec (RealT B V x))
    (hz : z ∈ tangent01 d x) :
    (vertical01 G x).mkQ z = d.op x (proj G x (vr z)) ∧
    cMap (proj G x) z = incl01 (proj G x (vr z)) := by
  obtain ⟨b, hb⟩ := (mem_tangent01 d x z).mp hz
  have hp := representative_projects d x b z hb
  have hr : proj G x (vr z) = b :=
    (realPartMap (proj G x) z).symm.trans (congrArg vr hp)
  rw [hr]
  exact ⟨hb, hp⟩

lemma mem01_of_projection (d : DBar G) (x : X) (b : B)
    (z : CVec (RealT B V x)) (hp : cMap (proj G x) z = incl01 b) :
    z ∈ tangent01 d x ↔ (vertical01 G x).mkQ z = d.op x b := by
  constructor
  · intro hz
    have h := (tangent_value d x z hz).1
    have he : proj G x (vr z) = b :=
      (realPartMap (proj G x) z).symm.trans (congrArg vr hp)
    rw [he] at h
    exact h
  · intro h
    exact (mem_tangent01 d x z).mpr ⟨b, h⟩

/-- Exactness at the middle term of ConjTangentSeq_eq. -/
theorem kernel01 (d : DBar G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ vertical01 G x ↔ z ∈ tangent01 d x ∧ cMap (proj G x) z = 0 := by
  have hq : (vertical01 G x).mkQ z = 0 ↔ z ∈ vertical01 G x := by
    simpa only [map_zero, sub_zero] using quotient_eq_iff (vertical01 G x) z 0
  constructor
  · intro hz
    refine ⟨(mem_tangent01 d x z).mpr ⟨0, ?_⟩,
      vertical_killed (proj G x) (G.J x) (G.square x) z hz⟩
    exact (hq.mpr hz).trans (map_zero (d.op x)).symm
  · rintro ⟨ht, hp⟩
    obtain ⟨b, hb⟩ := (mem_tangent01 d x z).mp ht
    have he : incl01 b = 0 := (representative_projects d x b z hb).symm.trans hp
    have hb0 : b = 0 := congrArg vr he
    rw [hb0, map_zero] at hb
    exact hq.mp hb

/-- Exactness at the middle term of HolTangentSeq_eq. -/
theorem kernel10 (d : DBar G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ conjugateSpace (vertical01 G x) ↔
      z ∈ tangent10 d x ∧ cMap (proj G x) z = 0 := by
  change barV z ∈ vertical01 G x ↔ barV z ∈ tangent01 d x ∧
    cMap (proj G x) z = 0
  rw [kernel01 d x (barV z), cMap_barV, zeroBarIff]

/-- The conjugate relative tangent consists precisely of (k,Jk). -/
theorem kernel01_vectors (d : DBar G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ tangent01 d x ∧ cMap (proj G x) z = 0 ↔
      ∃ k : (proj G x).ker, z = vec k.val (G.J x k).val := by
  rw [← kernel01 d x z]
  constructor
  · intro hz
    obtain ⟨k, hk⟩ :=
      (mem_antiVertical (proj G x) (G.J x) (G.square x) z).mp hz
    subst z
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact (mem_antiVertical (proj G x) (G.J x) (G.square x) _).mpr ⟨k, rfl⟩

/-- The relative holomorphic tangent consists precisely of (k,−Jk). -/
theorem kernel10_vectors (d : DBar G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ tangent10 d x ∧ cMap (proj G x) z = 0 ↔
      ∃ k : (proj G x).ker, z = vec k.val (-(G.J x k).val) := by
  have h := kernel01_vectors d x (barV z)
  rw [cMap_barV, zeroBarIff] at h
  change barV z ∈ tangent01 d x ∧ cMap (proj G x) z = 0 ↔ _
  refine h.trans ?_
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (barV_barV z).symm.trans (congrArg barV hk)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, barV_barV (vec k.val (G.J x k).val)⟩

/-- Surjectivity onto the conjugate base tangent in ConjTangentSeq_eq. -/
theorem image01 (d : DBar G) (x : X) :
    (cMap (proj G x)) '' (tangent01 d x : Set (CVec (RealT B V x))) =
      Set.range (fun b : B => incl01 b) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨b, hb⟩ := (mem_tangent01 d x z).mp hz
    exact ⟨b, (representative_projects d x b z hb).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨z, hz, hp⟩ := d.representatives x b
    exact ⟨z, (mem_tangent01 d x z).mpr ⟨b, hz⟩, hp⟩

/-- Surjectivity onto the holomorphic base tangent in HolTangentSeq_eq. -/
theorem image10 (d : DBar G) (x : X) :
    (cMap (proj G x)) '' (tangent10 d x : Set (CVec (RealT B V x))) =
      Set.range (fun b : B => incl10 b) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change barV z ∈ tangent01 d x at hz
    obtain ⟨b, hb⟩ := (mem_tangent01 d x (barV z)).mp hz
    have hp := representative_projects d x b (barV z) hb
    rw [cMap_barV] at hp
    have he := congrArg barV hp
    rw [barV_barV] at he
    exact ⟨b, he.symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨z, hz, hp⟩ := d.representatives x b
    refine ⟨barV z, ?_, ?_⟩
    · change barV (barV z) ∈ tangent01 d x
      rw [barV_barV]
      exact (mem_tangent01 d x z).mpr ⟨b, hz⟩
    · rw [cMap_barV]
      exact (congrArg barV hp).trans (show barV (incl01 b) = incl10 b by rfl)

/- The graph of the induced almost complex structure is obtained by
inverting the real-part coordinate on the antiholomorphic distribution. -/

private lemma realPart_injective (d : DBar G) (x : X)
    {z w : CVec (RealT B V x)} (hz : z ∈ tangent01 d x)
    (hw : w ∈ tangent01 d x) (e : vr z = vr w) : z = w := by
  have hp : cMap (proj G x) (z - w) = 0 := by
    rw [map_sub, (tangent_value d x z hz).2,
      (tangent_value d x w hw).2, e, sub_self]
  obtain ⟨k, hk⟩ := (kernel01_vectors d x (z - w)).mp
    ⟨(tangent01 d x).sub_mem hz hw, hp⟩
  have hr := congrArg vr (sub_eq_iff_eq_add.mp hk)
  rw [vr_add, e] at hr
  have h0 : k = 0 := by
    apply Subtype.ext
    change k.val = (0 : RealT B V x)
    have he : k.val + vr w = 0 + vr w := hr.symm.trans (zero_add _).symm
    exact add_right_cancel he
  rw [h0, map_zero] at hk
  apply sub_eq_zero.mp
  refine hk.trans ?_
  apply vec_ext <;> rfl

private lemma graph_exists (d : DBar G) (x : X) (u : RealT B V x) :
    ∃ a : RealT B V x, vec u a ∈ tangent01 d x := by
  obtain ⟨z, hz, hp⟩ := d.representatives x (proj G x u)
  have hr : proj G x (vr z) = proj G x u :=
    (realPartMap (proj G x) z).symm.trans (congrArg vr hp)
  let k : (proj G x).ker := ⟨u - vr z, by
    change proj G x (u - vr z) = 0
    rw [map_sub, hr, sub_self]⟩
  have hv : vec k.val (G.J x k).val ∈ tangent01 d x :=
    ((kernel01_vectors d x (vec k.val (G.J x k).val)).mpr ⟨k, rfl⟩).1
  have he : z + vec k.val (G.J x k).val = vec u (vi z + (G.J x k).val) := by
    apply vec_ext
    · rw [vr_add]
      change vr z + (u - vr z) = u
      abel
    · rw [vi_add]
      rfl
  refine ⟨vi z + (G.J x k).val, ?_⟩
  rw [← he]
  exact (tangent01 d x).add_mem
    ((mem_tangent01 d x z).mpr ⟨proj G x u, hz⟩) hv

private def graphValue (d : DBar G) (x : X) (u : RealT B V x) : RealT B V x :=
  Classical.choose (graph_exists d x u)

private lemma graphValue_mem (d : DBar G) (x : X) (u : RealT B V x) :
    vec u (graphValue d x u) ∈ tangent01 d x :=
  Classical.choose_spec (graph_exists d x u)

private lemma graph_unique (d : DBar G) (x : X) {u a b : RealT B V x}
    (ha : vec u a ∈ tangent01 d x) (hb : vec u b ∈ tangent01 d x) : a = b :=
  congrArg vi (realPart_injective d x ha hb rfl)

/-- The real tangent endomorphism determined by the Dolbeault operator. -/
def inducedJ (d : DBar G) (x : X) : RealT B V x →ₗ[ℝ] RealT B V x where
  toFun := graphValue d x
  map_add' u w := by
    have h := (tangent01 d x).add_mem (graphValue_mem d x u) (graphValue_mem d x w)
    rw [vecAdd] at h
    exact graph_unique d x (graphValue_mem d x (u + w)) h
  map_smul' a u := by
    have h := (tangent01 d x).smul_mem (a : ℂ) (graphValue_mem d x u)
    rw [vecReal] at h
    exact graph_unique d x (graphValue_mem d x (a • u)) h

lemma inducedJ_mem (d : DBar G) (x : X) (u : RealT B V x) :
    vec u (inducedJ d x u) ∈ tangent01 d x := graphValue_mem d x u

theorem tangent01_graph (d : DBar G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ tangent01 d x ↔ vi z = inducedJ d x (vr z) := by
  constructor
  · intro hz
    exact congrArg vi (realPart_injective d x hz (inducedJ_mem d x (vr z)) rfl)
  · intro h
    have e : z = vec (vr z) (inducedJ d x (vr z)) := by
      apply vec_ext
      · rfl
      · exact h
    have hm := inducedJ_mem d x (vr z)
    rw [← e] at hm
    exact hm

theorem tangent10_graph (d : DBar G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ tangent10 d x ↔ vi z = -(inducedJ d x (vr z)) := by
  change barV z ∈ tangent01 d x ↔ _
  rw [tangent01_graph]
  rw [show z = vec (vr z) (vi z) by apply vec_ext <;> rfl]
  change -(vi z) = inducedJ d x (vr z) ↔ vi z = -(inducedJ d x (vr z))
  constructor
  · intro h
    rw [← h, neg_neg]
  · intro h
    rw [h, neg_neg]

/-- Preservation of the graph by multiplication by i implies J² = −1. -/
theorem inducedJ_square (d : DBar G) (x : X) (u : RealT B V x) :
    inducedJ d x (inducedJ d x u) = -u := by
  have hm := (tangent01 d x).smul_mem Complex.I (inducedJ_mem d x u)
  rw [vecI] at hm
  have h := (tangent01_graph d x _).mp hm
  change u = inducedJ d x (-(inducedJ d x u)) at h
  rw [map_neg] at h
  have he := congrArg (fun w : RealT B V x => -w) h.symm
  change -(-(inducedJ d x (inducedJ d x u))) = -u at he
  rw [neg_neg] at he
  exact he

/-- Restriction recovers the given complex structure of each fiber. -/
theorem inducedJ_vertical (d : DBar G) (x : X) (k : (proj G x).ker) :
    inducedJ d x k.val = (G.J x k).val := by
  have h := ((kernel01_vectors d x (vec k.val (G.J x k).val)).mpr ⟨k, rfl⟩).1
  exact ((tangent01_graph d x _).mp h).symm

/-- The bundle differential intertwines the induced structure with i. -/
theorem inducedJ_projects (d : DBar G) (x : X) (u : RealT B V x) :
    proj G x (inducedJ d x u) = Complex.I • proj G x u :=
  congrArg vi (tangent_value d x (vec u (inducedJ d x u)) (inducedJ_mem d x u)).2

/-- The smooth coefficient of the quotient operator determines the
vertical component of J in every adapted chart. -/
theorem inducedJ_coordinates (d : DBar G) (c : Coord G) :
    ∃ g : (B × V) × B → V,
      ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
      ∀ (x : X), x ∈ c.total.source → ∀ u : RealT B V x,
        fiberD c.total x (inducedJ d x u) =
          Complex.I • (fiberD c.total x u - (2 : ℂ) •
            g (c.total x, baseD c.base (f x) (proj G x u))) := by
  obtain ⟨g, hg, he⟩ := d.coefficients c
  refine ⟨g, hg, ?_⟩
  intro x hx u
  let z := vec u (inducedJ d x u)
  let b := proj G x u
  have hq : (vertical01 G x).mkQ z = d.op x b :=
    (tangent_value d x z (inducedJ_mem d x u)).1
  apply recoverCoordinate
  exact he x hx b z hq

lemma tangent_intersection (d : DBar G) (x : X) (z : CVec (RealT B V x))
    (h10 : z ∈ tangent10 d x) (h01 : z ∈ tangent01 d x) : z = 0 := by
  have hp := (tangent10_graph d x z).mp h10
  have hm := (tangent01_graph d x z).mp h01
  let w := inducedJ d x (vr z)
  have hn : w = -w := hm.symm.trans hp
  have hz : w + w = 0 := by
    rw [← sub_neg_eq_add]
    exact sub_eq_zero.mpr hn
  have hw : inducedJ d x (vr z) = 0 := by
    change w = 0
    calc
      w = (2 : ℝ)⁻¹ • (w + w) := (halfSum w).symm
      _ = 0 := by rw [hz, smul_zero]
  have hh := inducedJ_square d x (vr z)
  rw [hw, map_zero] at hh
  apply vec_ext
  · have hr : vr z = 0 := by simpa using hh.symm
    exact hr
  · exact hm.trans hw

lemma tangent_decomposition (d : DBar G) (x : X) (z : CVec (RealT B V x)) :
    ∃ a ∈ tangent10 d x, ∃ b ∈ tangent01 d x, a + b = z := by
  let K := inducedJ d x
  let u := vr z
  let w := vi z
  let a := (2 : ℝ)⁻¹ • (u + K w)
  let b := (2 : ℝ)⁻¹ • (u - K w)
  have hs : K (K w) = -w := inducedJ_square d x w
  have hr : a + b = u := by
    change (2 : ℝ)⁻¹ • (u + K w) + (2 : ℝ)⁻¹ • (u - K w) = u
    rw [← smul_add, show u + K w + (u - K w) = u + u by abel, halfSum]
  have hi : -(K a) + K b = w := by
    change -(K ((2 : ℝ)⁻¹ • (u + K w))) + K ((2 : ℝ)⁻¹ • (u - K w)) = w
    rw [map_smul, map_smul, map_add, map_sub, hs, ← smul_neg, ← smul_add,
      show -(K u + (-w)) + (K u - (-w)) = w + w by abel, halfSum]
  refine ⟨vec a (-(K a)), (tangent10_graph d x _).mpr rfl,
    vec b (K b), (tangent01_graph d x _).mpr rfl, ?_⟩
  apply vec_ext
  · rw [vr_add]
    exact hr
  · rw [vi_add]
    exact hi

/-- The two induced tangent spaces are complementary for every d. -/
theorem tangentComplementary (d : DBar G) (x : X) :
    IsCompl (tangent10 d x) (tangent01 d x) := by
  constructor
  · rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    intro z hz
    have hzero : z = 0 := tangent_intersection d x z hz.1 hz.2
    subst z
    exact (⊥ : Submodule ℂ (CVec (RealT B V x))).zero_mem
  · rw [codisjoint_iff]
    refine le_antisymm le_top ?_
    intro z _
    exact Submodule.mem_sup.mpr (tangent_decomposition d x z)

section Purity

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections

/-- On TX the restricted differential has base parameter df(vr z).
This right inverse condition is equivalent to the full equation in the
complexified base tangent, using the image calculation for TX. -/
theorem rightInverse10_iff (d : DBar G) (x : X)
    (s : B →ₗ[ℂ] ↥(tangent10 d x)) :
    Function.RightInverse (fun b : B => s b)
      (fun z : ↥(tangent10 d x) => proj G x (vr z.val)) ↔
      ∀ b : B, cMap (proj G x) (s b).val = incl10 b := by
  constructor
  · intro h b
    have hm : cMap (proj G x) (s b).val ∈ Set.range (fun a : B => incl10 a) := by
      rw [← image10 d x]
      exact ⟨(s b).val, (s b).property, rfl⟩
    obtain ⟨a, ha⟩ := hm
    have he : a = b := (congrArg vr ha).trans
      ((realPartMap (proj G x) (s b).val).trans (h b))
    exact ha.symm.trans (congrArg (fun u : B => incl10 u) he)
  · intro h b
    exact (realPartMap (proj G x) (s b).val).symm.trans (congrArg vr (h b))

/-- On the conjugate of TX the restricted differential has value in
Conj B. The equation is verified on the whole conjugate domain. -/
theorem rightInverse01_iff (d : DBar G) (x : X)
    (s : Conj B →ₗ[ℂ] ↥(tangent01 d x)) :
    Function.RightInverse (fun w : Conj B => s w)
      (fun z : ↥(tangent01 d x) => toConj (proj G x (vr z.val))) ↔
      ∀ w : Conj B, cMap (proj G x) (s w).val = incl01 (ofConj w) := by
  constructor
  · intro h w
    have he : proj G x (vr (s w).val) = ofConj w :=
      congrArg (@ofConj B) (h w)
    exact (tangent_value d x (s w).val (s w).property).2.trans
      (congrArg (fun b : B => incl01 b) he)
  · intro h w
    have he : proj G x (vr (s w).val) = ofConj w :=
      (realPartMap (proj G x) (s w).val).symm.trans (congrArg vr (h w))
    exact congrArg (@toConj B) he

/-- Definition 2.13 for a (1,0)-connection. The given lift must be the
inclusion of a complex-linear right inverse in HolTangentSeq_eq. Both
vertical coordinate blocks of this right inverse must be smooth. -/
def pure10 (d : DBar G) (n : Connection10 G) : Prop :=
  ∃ s : (x : X) → B →ₗ[ℂ] ↥(tangent10 d x),
    (∀ (x : X) (b : B), (s x b).val = n.val x b) ∧
    (∀ x : X, Function.RightInverse (fun b : B => s x b)
      (fun z : ↥(tangent10 d x) => proj G x (vr z.val))) ∧
    SmoothBlock G (fun x b => (s x b).val) ∧
    SmoothBlock G (fun x b => barV (s x b).val)

/-- Definition 2.13 for a (0,1)-connection. The right inverse in
ConjTangentSeq_eq is complex-linear on the conjugate base tangent and
has both smooth coordinate blocks. -/
def pure01 (d : DBar G) (n : Connection01 G) : Prop :=
  ∃ s : (x : X) → Conj B →ₗ[ℂ] ↥(tangent01 d x),
    (∀ (x : X) (w : Conj B), (s x w).val = n.val x w) ∧
    (∀ x : X, Function.RightInverse (fun w : Conj B => s x w)
      (fun z : ↥(tangent01 d x) => toConj (proj G x (vr z.val)))) ∧
    SmoothBlock G (fun x b => (s x (toConj b)).val) ∧
    SmoothBlock G (fun x b => barV (s x (toConj b)).val)

/-- The image criterion for HolTangentSeq_eq. In the reverse direction
the corestricted lift inherits its two smooth blocks, and its right
inverse law follows from the actual projection equation of IsLift10. -/
theorem pure10_iff_image (d : DBar G) (n : Connection10 G) :
    pure10 d n ↔ ∀ x : X, Set.range (fun b : B => n.val x b) ⊆
      (tangent10 d x : Set (CVec (RealT B V x))) := by
  constructor
  · rintro ⟨s, hs, _⟩ x z ⟨b, rfl⟩
    change n.val x b ∈ tangent10 d x
    rw [← hs x b]
    exact (s x b).property
  · intro h
    let s : (x : X) → B →ₗ[ℂ] ↥(tangent10 d x) :=
      fun x => (n.val x).codRestrict (tangent10 d x) (fun b => h x ⟨b, rfl⟩)
    have hn := (isLift10_iff G n.val).mp n.property
    refine ⟨s, fun _ _ => rfl, ?_, hn.2.1, hn.2.2⟩
    intro x
    exact (rightInverse10_iff d x (s x)).mpr (hn.1 x)

/-- The image criterion for ConjTangentSeq_eq. The projection and both
smoothness requirements are recovered from IsLift01 on the given lift. -/
theorem pure01_iff_image (d : DBar G) (n : Connection01 G) :
    pure01 d n ↔ ∀ x : X, Set.range (fun w : Conj B => n.val x w) ⊆
      (tangent01 d x : Set (CVec (RealT B V x))) := by
  constructor
  · rintro ⟨s, hs, _⟩ x z ⟨w, rfl⟩
    change n.val x w ∈ tangent01 d x
    rw [← hs x w]
    exact (s x w).property
  · intro h
    let s : (x : X) → Conj B →ₗ[ℂ] ↥(tangent01 d x) :=
      fun x => (n.val x).codRestrict (tangent01 d x) (fun w => h x ⟨w, rfl⟩)
    have hn := (isLift01_iff G n.val).mp n.property
    refine ⟨s, fun _ _ => rfl, ?_, hn.2.1, hn.2.2⟩
    intro x
    exact (rightInverse01_iff d x (s x)).mpr (hn.1 x)

/-- The observation following Definition 2.13 for a (0,1)-connection.
Its quotient operator is exactly the prescribed Dolbeault operator. -/
theorem pure01_iff_induces (d : DBar G) (n : Connection01 G) :
    pure01 d n ↔ ∀ (x : X) (w : Conj B),
      (vertical01 G x).mkQ (n.val x w) = dbarFieldEquiv G d.op x w := by
  rw [pure01_iff_image]
  constructor
  · intro h x w
    have hm : n.val x w ∈ tangent01 d x := h x ⟨w, rfl⟩
    have hp := ((isLift01_iff G n.val).mp n.property).1 x w
    exact (mem01_of_projection d x (ofConj w) (n.val x w) hp).mp hm
  · rintro h x z ⟨w, rfl⟩
    exact (mem_tangent01 d x (n.val x w)).mpr ⟨ofConj w, h x w⟩

/-- The conjugate of a pure (1,0)-connection induces that same operator. -/
theorem pure10_iff_induces (d : DBar G) (n : Connection10 G) :
    pure10 d n ↔ ∀ (x : X) (b : B),
      (vertical01 G x).mkQ (barV (n.val x b)) = d.op x b := by
  rw [pure10_iff_image]
  constructor
  · intro h x b
    have hm : n.val x b ∈ tangent10 d x := h x ⟨b, rfl⟩
    change barV (n.val x b) ∈ tangent01 d x at hm
    have hp : cMap (proj G x) (barV (n.val x b)) = incl01 b := by
      rw [cMap_barV, ((isLift10_iff G n.val).mp n.property).1 x b]
      exact barV_barV (incl01 b)
    exact (mem01_of_projection d x b (barV (n.val x b)) hp).mp hm
  · rintro h x z ⟨b, rfl⟩
    exact (mem_tangent01 d x (barV (n.val x b))).mpr ⟨b, h x b⟩

/-- The sum of the two independent complex-linear restrictions. -/
def totalLift (n : ComplexConnection G) (x : X) :=
  LinearMap.coprod (n.1.val x) (n.2.val x)

theorem totalLift_on10 (n : ComplexConnection G) (x : X) (b : B) :
    totalLift n x (b, 0) = n.1.val x b := by
  change n.1.val x b + n.2.val x 0 = n.1.val x b
  rw [map_zero, add_zero]

theorem totalLift_on01 (n : ComplexConnection G) (x : X) (w : Conj B) :
    totalLift n x (0, w) = n.2.val x w := by
  change n.1.val x 0 + n.2.val x w = n.2.val x w
  rw [map_zero, zero_add]

/-- The sum lifts the full split complexified base vector. -/
theorem totalLift_projects (n : ComplexConnection G) (x : X)
    (b : B) (w : Conj B) :
    cMap (proj G x) (totalLift n x (b, w)) = incl10 b + incl01 (ofConj w) := by
  change cMap (proj G x) (n.1.val x b + n.2.val x w) = _
  obtain ⟨hp, hq⟩ := connection_projections G n
  rw [map_add, hp x b, hq x w]

/-- Li–Sheng, Definition 2.13. A complex connection is pure with respect
to d precisely when its two components are smooth splittings of the two
respective tangent sequences induced by this same d. -/
def pureComplexConnection (d : DBar G) (n : ComplexConnection G) : Prop :=
  pure10 d n.1 ∧ pure01 d n.2

/-- The equivalent pair of image inclusions for the restrictions of
the sum, with no conjugacy relation imposed between the two lifts. -/
theorem pureComplexConnection_iff_images (d : DBar G) (n : ComplexConnection G) :
    pureComplexConnection d n ↔
      (∀ x : X, Set.range (fun b : B => totalLift n x (b, 0)) ⊆
        (tangent10 d x : Set (CVec (RealT B V x)))) ∧
      (∀ x : X, Set.range (fun w : Conj B => totalLift n x (0, w)) ⊆
        (tangent01 d x : Set (CVec (RealT B V x)))) := by
  unfold pureComplexConnection
  rw [pure10_iff_image, pure01_iff_image]
  simp only [totalLift_on10, totalLift_on01]

end Purity

end NzLean.DifferentialGeometry.Definition213

end
