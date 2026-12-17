import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative

/-
Li–Sheng, arXiv:2602.13838v3, §6.1, Lemma 6.1 (lem:real_beta).

The complexified tangent is represented by its real and imaginary
components. The holomorphic tangent is the +i eigenspace of the
complexified endomorphism. Its real-part coordinate has inverse
u ↦ (u, -Ju). The decomposition used in the paper uses half this
coordinate. Both conventions are related explicitly below.

This supplies the twisting-map correspondence. The parent Theorem
1.16 = 6.32 still requires the geometry of arbitrary curve families,
the moduli spaces and the nonabelian Hodge comparison.
-/

noncomputable section

open scoped Manifold ContDiff

namespace NzLean.VariationNonabelianHodgeStructure.Lemma61

set_option maxHeartbeats 2700000

/- The scalar identity from PaperGeometry also gives the corresponding
identity on complex modules without a chosen norm. -/
private lemma scalarParts {W : Type*} [AddCommGroup W] [Module ℂ W]
    (a : ℂ) (w : W) :
    a • w = (a.re : ℂ) • w + (a.im : ℂ) • (Complex.I • w) := by
  have h := NonlinearHodge.PaperGeometry.complex_smul_split a (1 : ℂ)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a.re (1 : ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ) a.im (Complex.I • (1 : ℂ))] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [smul_smul, ← add_smul]
  exact congrArg (fun c : ℂ => c • w) h

/-- The real-coordinate model of the complexification V + iV. -/
def Complexified (V : Type*) := V × V

section Fibers

variable {V : Type*}

def parts (r t : V) : Complexified V := (r, t)

def realPart (z : Complexified V) : V := (show V × V from z).1

def imagPart (z : Complexified V) : V := (show V × V from z).2

@[simp] lemma realPart_parts (r t : V) : realPart (parts r t) = r := rfl

@[simp] lemma imagPart_parts (r t : V) : imagPart (parts r t) = t := rfl

lemma complexified_ext {z w : Complexified V}
    (hr : realPart z = realPart w) (hi : imagPart z = imagPart w) : z = w := by
  exact Prod.ext hr hi

variable [AddCommGroup V]

instance : AddCommGroup (Complexified V) :=
  inferInstanceAs (AddCommGroup (V × V))

@[simp] lemma realPart_add (z w : Complexified V) :
    realPart (z + w) = realPart z + realPart w := rfl

@[simp] lemma imagPart_add (z w : Complexified V) :
    imagPart (z + w) = imagPart z + imagPart w := rfl

def realIn (u : V) : Complexified V := parts u 0

def bar (z : Complexified V) : Complexified V :=
  parts (realPart z) (-(imagPart z))

lemma real_sum (z : Complexified V) :
    realIn (realPart z + realPart z) = z + bar z := by
  apply complexified_ext
  · rfl
  · change (0 : V) = imagPart z + -(imagPart z)
    simp

variable [Module ℝ V]

private def scalePair (a : ℂ) (z : V × V) : V × V :=
  (a.re • z.1 - a.im • z.2, a.re • z.2 + a.im • z.1)

instance : Module ℂ (Complexified V) where
  smul a z := scalePair a (z : V × V)
  one_smul z := by
    change scalePair 1 (z : V × V) = (z : V × V)
    apply Prod.ext <;> simp [scalePair]
  mul_smul a b z := by
    change scalePair (a * b) (z : V × V) =
      scalePair a (scalePair b (z : V × V))
    apply Prod.ext <;>
      simp only [scalePair, Complex.mul_re, Complex.mul_im, sub_smul,
        add_smul, smul_sub, smul_add, smul_smul] <;> abel
  smul_zero a := by
    change scalePair a ((0, 0) : V × V) = ((0, 0) : V × V)
    simp [scalePair]
  smul_add a z w := by
    apply complexified_ext
    · change a.re • (realPart z + realPart w) -
          a.im • (imagPart z + imagPart w) =
          (a.re • realPart z - a.im • imagPart z) +
          (a.re • realPart w - a.im • imagPart w)
      rw [smul_add, smul_add]
      abel
    · change a.re • (imagPart z + imagPart w) +
          a.im • (realPart z + realPart w) =
          (a.re • imagPart z + a.im • realPart z) +
          (a.re • imagPart w + a.im • realPart w)
      rw [smul_add, smul_add]
      abel
  add_smul a b z := by
    change scalePair (a + b) (z : V × V) =
      scalePair a (z : V × V) + scalePair b (z : V × V)
    apply Prod.ext <;> simp [scalePair, add_smul] <;> abel
  zero_smul z := by
    change scalePair 0 (z : V × V) = ((0, 0) : V × V)
    simp [scalePair]

@[simp] lemma realPart_smul (a : ℂ) (z : Complexified V) :
    realPart (a • z) = a.re • realPart z - a.im • imagPart z := rfl

@[simp] lemma imagPart_smul (a : ℂ) (z : Complexified V) :
    imagPart (a • z) = a.re • imagPart z + a.im • realPart z := rfl

private lemma realPart_cast_smul (r : ℝ) (z : Complexified V) :
    realPart ((r : ℂ) • z) = r • realPart z := by
  rw [realPart_smul]
  simp

private lemma imagPart_cast_smul (r : ℝ) (z : Complexified V) :
    imagPart ((r : ℂ) • z) = r • imagPart z := by
  rw [imagPart_smul]
  simp

private def actPair (g : V →ₗ[ℝ] V) (z : Complexified V) : Complexified V :=
  parts (g (realPart z)) (g (imagPart z))

private lemma actPair_add (g : V →ₗ[ℝ] V) (z w : Complexified V) :
    actPair g (z + w) = actPair g z + actPair g w := by
  apply complexified_ext <;> simp [actPair]

private lemma actPair_real (g : V →ₗ[ℝ] V) (r : ℝ) (z : Complexified V) :
    actPair g ((r : ℂ) • z) = (r : ℂ) • actPair g z := by
  apply complexified_ext
  · change g (realPart ((r : ℂ) • z)) = realPart ((r : ℂ) • actPair g z)
    rw [realPart_cast_smul, realPart_cast_smul]
    exact map_smul g r (realPart z)
  · change g (imagPart ((r : ℂ) • z)) = imagPart ((r : ℂ) • actPair g z)
    rw [imagPart_cast_smul, imagPart_cast_smul]
    exact map_smul g r (imagPart z)

private lemma actPair_I (g : V →ₗ[ℝ] V) (z : Complexified V) :
    actPair g (Complex.I • z) = Complex.I • actPair g z := by
  apply complexified_ext <;> simp [actPair]

/-- Complex-linear extension of a real endomorphism, acting separately
on the real and imaginary components. -/
def complexify (g : V →ₗ[ℝ] V) : Complexified V →ₗ[ℂ] Complexified V where
  toFun := actPair g
  map_add' := actPair_add g
  map_smul' := by
    intro a z
    change actPair g (a • z) = a • actPair g z
    rw [scalarParts a z, scalarParts a (actPair g z), actPair_add,
      actPair_real, actPair_real, actPair_I]

@[simp] lemma realPart_complexify (g : V →ₗ[ℝ] V) (z : Complexified V) :
    realPart (complexify g z) = g (realPart z) := rfl

@[simp] lemma imagPart_complexify (g : V →ₗ[ℝ] V) (z : Complexified V) :
    imagPart (complexify g z) = g (imagPart z) := rfl

/-- The holomorphic tangent fiber is ker(Jᶜ - i id). -/
def holSpace (J : V →ₗ[ℝ] V) : Submodule ℂ (Complexified V) :=
  LinearMap.ker (complexify J - Complex.I •
    (LinearMap.id : Complexified V →ₗ[ℂ] Complexified V))

lemma mem_holSpace (J : V →ₗ[ℝ] V) (z : Complexified V) :
    z ∈ holSpace J ↔ complexify J z = Complex.I • z := by
  rw [holSpace, LinearMap.mem_ker]
  change complexify J z - Complex.I • z = 0 ↔ complexify J z = Complex.I • z
  exact sub_eq_zero

/-- The inverse of real-part projection on the +i eigenspace. -/
def graph (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) (u : V) : holSpace J :=
  ⟨parts u (-(J u)), by
    rw [mem_holSpace]
    apply complexified_ext <;> simp [hJ]⟩

lemma re_graph (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) (u : V) :
    realPart (graph J hJ u).val = u := rfl

lemma imag_eq {J : V →ₗ[ℝ] V} (z : holSpace J) :
    imagPart z.val = -(J (realPart z.val)) := by
  have h : J (realPart z.val) = -(imagPart z.val) := by
    simpa using congrArg realPart ((mem_holSpace J z.val).mp z.property)
  rw [h, neg_neg]

lemma hol_ext {J : V →ₗ[ℝ] V} {z w : holSpace J}
    (h : realPart z.val = realPart w.val) : z = w := by
  apply Subtype.ext
  apply complexified_ext
  · exact h
  · rw [imag_eq z, imag_eq w, h]

lemma graph_re (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) (z : holSpace J) :
    graph J hJ (realPart z.val) = z := by
  apply hol_ext
  rfl

lemma re_smul_real {J : V →ₗ[ℝ] V} (r : ℝ) (z : holSpace J) :
    realPart (((r : ℂ) • z : holSpace J).val) = r • realPart z.val := by
  change realPart ((r : ℂ) • z.val) = r • realPart z.val
  exact realPart_cast_smul r z.val

lemma re_smul_I {J : V →ₗ[ℝ] V} (z : holSpace J) :
    realPart ((Complex.I • z : holSpace J).val) = J (realPart z.val) := by
  change realPart (Complex.I • z.val) = realPart (complexify J z.val)
  exact congrArg realPart ((mem_holSpace J z.val).mp z.property).symm

lemma graph_add (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) (u v : V) :
    graph J hJ (u + v) = graph J hJ u + graph J hJ v := by
  apply hol_ext
  rfl

lemma graph_smul (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) (r : ℝ) (u : V) :
    graph J hJ (r • u) = (r : ℂ) • graph J hJ u := by
  apply hol_ext
  exact (re_smul_real r (graph J hJ u)).symm

lemma graph_J (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) (u : V) :
    graph J hJ (J u) = Complex.I • graph J hJ u := by
  apply hol_ext
  exact (re_smul_I (graph J hJ u)).symm

/-- The unique decomposition u = v + conjugate(v) from Lemma 6.1. -/
lemma holomorphic_decomposition (J : V →ₗ[ℝ] V)
    (hJ : ∀ u, J (J u) = -u) (u : V) :
    ∃! v : holSpace J, realIn u = v.val + bar v.val := by
  refine ⟨graph J hJ ((2 : ℝ)⁻¹ • u), ?_, ?_⟩
  · change realIn u = (graph J hJ ((2 : ℝ)⁻¹ • u)).val +
        bar (graph J hJ ((2 : ℝ)⁻¹ • u)).val
    rw [← real_sum, re_graph, ← two_smul ℝ,
      smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · intro v hv
    apply hol_ext
    have hu : u = realPart v.val + realPart v.val := congrArg realPart hv
    rw [re_graph, hu, ← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Realification by the canonical real-part coordinates on the two
holomorphic tangent fibers. -/
def realFiber (J K : V →ₗ[ℝ] V)
    (hJ : ∀ u, J (J u) = -u) (hK : ∀ u, K (K u) = -u)
    (f : holSpace J ≃ₗ[ℂ] holSpace K) : V ≃ₗ[ℝ] V where
  toFun u := realPart (f (graph J hJ u)).val
  invFun u := realPart (f.symm (graph K hK u)).val
  left_inv := by
    intro u
    change realPart (f.symm (graph K hK (realPart (f (graph J hJ u)).val))).val = u
    rw [graph_re, LinearEquiv.symm_apply_apply, re_graph]
  right_inv := by
    intro u
    change realPart (f (graph J hJ (realPart (f.symm (graph K hK u)).val))).val = u
    rw [graph_re, LinearEquiv.apply_symm_apply, re_graph]
  map_add' := by
    intro u v
    change realPart (f (graph J hJ (u + v))).val =
      realPart (f (graph J hJ u) + f (graph J hJ v)).val
    rw [graph_add, map_add]
  map_smul' := by
    intro r u
    change realPart (f (graph J hJ (r • u))).val =
      r • realPart (f (graph J hJ u)).val
    rw [graph_smul, map_smul, re_smul_real]

lemma realFiber_comm (J K : V →ₗ[ℝ] V)
    (hJ : ∀ u, J (J u) = -u) (hK : ∀ u, K (K u) = -u)
    (f : holSpace J ≃ₗ[ℂ] holSpace K) (u : V) :
    realFiber J K hJ hK f (J u) = K (realFiber J K hJ hK f u) := by
  change realPart (f (graph J hJ (J u))).val =
    K (realPart (f (graph J hJ u)).val)
  rw [graph_J, map_smul, re_smul_I]

/-- The identification respects identities and composition fiberwise. -/
lemma realFiber_refl (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) :
    realFiber J J hJ hJ (LinearEquiv.refl ℂ (holSpace J)) =
      LinearEquiv.refl ℝ V := by
  apply LinearEquiv.ext
  intro u
  rfl

lemma realFiber_trans (J K L : V →ₗ[ℝ] V)
    (hJ : ∀ u, J (J u) = -u) (hK : ∀ u, K (K u) = -u)
    (hL : ∀ u, L (L u) = -u)
    (f : holSpace J ≃ₗ[ℂ] holSpace K) (g : holSpace K ≃ₗ[ℂ] holSpace L) :
    realFiber J L hJ hL (f.trans g) =
      (realFiber J K hJ hK f).trans (realFiber K L hK hL g) := by
  apply LinearEquiv.ext
  intro u
  change realPart (g (f (graph J hJ u))).val =
    realPart (g (graph K hK (realPart (f (graph J hJ u)).val))).val
  rw [graph_re]

lemma inverse_comm (J K : V →ₗ[ℝ] V) (g : V ≃ₗ[ℝ] V)
    (h : ∀ u, g (J u) = K (g u)) :
    ∀ u, g.symm (K u) = J (g.symm u) := by
  intro u
  apply g.injective
  rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]

/-- Complexification carries the +i eigenspace of J into that of K.
This is the eigenvalue computation in the converse direction. -/
def complexRestrict (J K : V →ₗ[ℝ] V) (g : V ≃ₗ[ℝ] V)
    (h : ∀ u, g (J u) = K (g u)) (z : holSpace J) : holSpace K :=
  ⟨complexify g.toLinearMap z.val, by
    rw [mem_holSpace]
    have hc : complexify K (complexify g.toLinearMap z.val) =
        complexify g.toLinearMap (complexify J z.val) := by
      apply complexified_ext
      · exact (h (realPart z.val)).symm
      · exact (h (imagPart z.val)).symm
    rw [hc, (mem_holSpace J z.val).mp z.property, map_smul]⟩

/-- Restricting the complexifications of g and its inverse gives a
complex-linear equivalence of the holomorphic tangent fibers. -/
def complexFiber (J K : V →ₗ[ℝ] V) (g : V ≃ₗ[ℝ] V)
    (h : ∀ u, g (J u) = K (g u)) : holSpace J ≃ₗ[ℂ] holSpace K where
  toFun := complexRestrict J K g h
  invFun := complexRestrict K J g.symm (inverse_comm J K g h)
  left_inv := by
    intro z
    apply hol_ext
    exact g.symm_apply_apply (realPart z.val)
  right_inv := by
    intro z
    apply hol_ext
    exact g.apply_symm_apply (realPart z.val)
  map_add' := by
    intro z w
    apply Subtype.ext
    exact map_add (complexify g.toLinearMap) z.val w.val
  map_smul' := by
    intro a z
    apply Subtype.ext
    exact map_smul (complexify g.toLinearMap) a z.val

end Fibers

section Bundles

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (Y : Type*)
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- Smoothness of the induced map on the actual real tangent bundle,
covering the identity of Y. -/
def smoothOver (f : ∀ y : Y, TangentSpace I y → TangentSpace I y) : Prop :=
  ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : TangentBundle I Y =>
      (⟨p.1, f p.1 p.2⟩ : TangentBundle I Y))

lemma smoothOver_comp {f g : ∀ y : Y, TangentSpace I y → TangentSpace I y}
    (hf : smoothOver I Y f) (hg : smoothOver I Y g) :
    smoothOver I Y (fun y u => f y (g y u)) := by
  unfold smoothOver at hf hg ⊢
  exact hf.comp hg

/-- An integrable complex structure on the given smooth manifold.
Integrability is expressed by local smooth coordinates into open
subsets of complex Euclidean space in which J acts by i.
The correspondence only uses the square and smoothness of J. -/
structure ComplexStructure where
  J : ∀ y : Y, TangentSpace I y →ₗ[ℝ] TangentSpace I y
  square : ∀ (y : Y) (u : TangentSpace I y), J y (J y u) = -u
  smooth : smoothOver I Y (fun y u => J y u)
  charts : ∀ y : Y, ∃ n : ℕ, ∃ U : Set Y, ∃ W : Set (Fin n → ℂ),
    ∃ f : Y → (Fin n → ℂ), ∃ g : (Fin n → ℂ) → Y,
      y ∈ U ∧ IsOpen U ∧ IsOpen W ∧
      (∀ p ∈ U, f p ∈ W ∧ g (f p) = p) ∧
      (∀ w ∈ W, g w ∈ U ∧ f (g w) = w) ∧
      ContMDiffOn I 𝓘(ℝ, (Fin n → ℂ)) ∞ f U ∧
      ContMDiffOn 𝓘(ℝ, (Fin n → ℂ)) I ∞ g W ∧
      ∀ p ∈ U, ∀ u : TangentSpace I p,
        (show Fin n → ℂ from mfderiv I 𝓘(ℝ, (Fin n → ℂ)) f p (J p u)) =
          Complex.I • (show Fin n → ℂ from
            mfderiv I 𝓘(ℝ, (Fin n → ℂ)) f p u)

variable {I Y}

/-- The actual (1,0) subspace in each complexified tangent fiber. -/
abbrev HolTangent (A : ComplexStructure I Y) (y : Y) := holSpace (A.J y)

/-- The imaginary component of the graph coordinate is smooth since
-J = J³ on the real tangent bundle. -/
lemma smoothImaginary (A : ComplexStructure I Y) :
    smoothOver I Y (fun y u => -(A.J y u)) := by
  have h : (fun (y : Y) (u : TangentSpace I y) => -(A.J y u)) =
      (fun (y : Y) (u : TangentSpace I y) => A.J y (A.J y (A.J y u))) := by
    funext y u
    exact (A.square y (A.J y u)).symm
  rw [h]
  exact smoothOver_comp I Y A.smooth (smoothOver_comp I Y A.smooth A.smooth)

/-- Smoothness in the graph coordinates of the holomorphic tangent.
Both ambient tangent components are checked. Real-part projection
and graph are inverse by re_graph and graph_re, and the imaginary
component of the graph is smooth by smoothImaginary. -/
def smoothHol (A B : ComplexStructure I Y)
    (f : ∀ y : Y, HolTangent A y → HolTangent B y) : Prop :=
  smoothOver I Y (fun y u =>
    realPart (f y (graph (A.J y) (A.square y) u)).val) ∧
  smoothOver I Y (fun y u =>
    imagPart (f y (graph (A.J y) (A.square y) u)).val)

/-- Smooth complex vector bundle isomorphisms over the identity. -/
abbrev ComplexIso (A B : ComplexStructure I Y) :=
  { f : (∀ y : Y, HolTangent A y ≃ₗ[ℂ] HolTangent B y) //
    smoothHol A B (fun y v => f y v) ∧
    smoothHol B A (fun y v => (f y).symm v) }

/-- Smooth real tangent bundle isomorphisms intertwining J_A and J_B. -/
abbrev RealIso (A B : ComplexStructure I Y) :=
  { g : (∀ y : Y, TangentSpace I y ≃ₗ[ℝ] TangentSpace I y) //
    (∀ (y : Y) (u : TangentSpace I y), g y (A.J y u) = B.J y (g y u)) ∧
    smoothOver I Y (fun y u => g y u) ∧
    smoothOver I Y (fun y u => (g y).symm u) }

def toReal (A B : ComplexStructure I Y) (f : ComplexIso A B) : RealIso A B := by
  refine ⟨fun y => realFiber (A.J y) (B.J y) (A.square y) (B.square y)
    (f.val y), ?_, ?_, ?_⟩
  · intro y u
    exact realFiber_comm (A.J y) (B.J y) (A.square y) (B.square y) (f.val y) u
  · exact f.property.1.1
  · exact f.property.2.1

lemma smoothRestriction (A B : ComplexStructure I Y)
    (g : ∀ y : Y, TangentSpace I y ≃ₗ[ℝ] TangentSpace I y)
    (h : ∀ (y : Y) (u : TangentSpace I y), g y (A.J y u) = B.J y (g y u))
    (hs : smoothOver I Y (fun y u => g y u)) :
    smoothHol A B (fun y v => complexFiber (A.J y) (B.J y) (g y) (h y) v) := by
  constructor
  · exact hs
  · exact smoothOver_comp I Y hs (smoothImaginary A)

def toComplex (A B : ComplexStructure I Y) (g : RealIso A B) : ComplexIso A B := by
  refine ⟨fun y => complexFiber (A.J y) (B.J y) (g.val y) (g.property.1 y),
    ?_, ?_⟩
  · exact smoothRestriction A B g.val g.property.1 g.property.2.1
  · exact smoothRestriction B A (fun y => (g.val y).symm)
      (fun y => inverse_comm (A.J y) (B.J y) (g.val y) (g.property.1 y))
      g.property.2.2

/-- The two smooth bundle constructions are mutually inverse. -/
def correspondence (A B : ComplexStructure I Y) : ComplexIso A B ≃ RealIso A B where
  toFun := toReal A B
  invFun := toComplex A B
  left_inv := by
    intro f
    apply Subtype.ext
    funext y
    apply LinearEquiv.ext
    intro z
    apply hol_ext
    change realPart (f.val y (graph (A.J y) (A.square y) (realPart z.val))).val =
      realPart (f.val y z).val
    rw [graph_re]
  right_inv := by
    intro g
    apply Subtype.ext
    funext y
    apply LinearEquiv.ext
    intro u
    rfl

lemma smoothHol_comp (A B C : ComplexStructure I Y)
    {f : ∀ y : Y, HolTangent A y → HolTangent B y}
    {g : ∀ y : Y, HolTangent B y → HolTangent C y}
    (hf : smoothHol A B f) (hg : smoothHol B C g) :
    smoothHol A C (fun y v => g y (f y v)) := by
  constructor
  · simpa only [graph_re] using (smoothOver_comp I Y hg.1 hf.1)
  · simpa only [graph_re] using (smoothOver_comp I Y hg.2 hf.1)

/-- Composition of smooth complex bundle isomorphisms. -/
def complexComposite (A B C : ComplexStructure I Y)
    (f : ComplexIso A B) (g : ComplexIso B C) : ComplexIso A C := by
  refine ⟨fun y => (f.val y).trans (g.val y), ?_, ?_⟩
  · exact smoothHol_comp A B C
      (f := fun y v => f.val y v) (g := fun y v => g.val y v)
      f.property.1 g.property.1
  · exact smoothHol_comp C B A
      (f := fun y v => (g.val y).symm v) (g := fun y v => (f.val y).symm v)
      g.property.2 f.property.2

/-- Naturality under composition of smooth bundle isomorphisms. -/
lemma correspondence_trans (A B C : ComplexStructure I Y)
    (f : ComplexIso A B) (g : ComplexIso B C) (y : Y) :
    (correspondence A C (complexComposite A B C f g)).val y =
      ((correspondence A B f).val y).trans ((correspondence B C g).val y) := by
  exact realFiber_trans (A.J y) (B.J y) (C.J y)
    (A.square y) (B.square y) (C.square y) (f.val y) (g.val y)

/-- Li–Sheng, Lemma 6.1. The equivalence is characterized by the
paper's conjugate-sum formula in the forward direction and restriction
of complexification in the inverse direction. The identity and
composition lemmas establish naturality of this construction. -/
theorem realBeta (A B : ComplexStructure I Y) :
    ∃ e : ComplexIso A B ≃ RealIso A B,
      (∀ (f : ComplexIso A B) (y : Y) (u : TangentSpace I y)
          (v : HolTangent A y),
        realIn u = v.val + bar v.val →
        realIn ((e f).val y u) =
          (f.val y v).val + bar (f.val y v).val) ∧
      (∀ (g : RealIso A B) (y : Y) (v : HolTangent A y),
        ((e.symm g).val y v).val = complexify (g.val y).toLinearMap v.val) := by
  refine ⟨correspondence A B, ?_, ?_⟩
  · intro f y u v hu
    have huv : u = realPart v.val + realPart v.val := congrArg realPart hu
    have h : (correspondence A B f).val y (realPart v.val) =
        realPart (f.val y v).val := by
      change realPart (f.val y (graph (A.J y) (A.square y) (realPart v.val))).val =
        realPart (f.val y v).val
      rw [graph_re]
    rw [huv, map_add, h, real_sum]
  · intro g y v
    rfl

end Bundles

end NzLean.VariationNonabelianHodgeStructure.Lemma61

end
