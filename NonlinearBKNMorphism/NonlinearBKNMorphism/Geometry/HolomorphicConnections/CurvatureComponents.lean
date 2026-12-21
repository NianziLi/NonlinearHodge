import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

/-!
# The two components of the curvature tensor in Proposition 2.27

Li–Sheng, arXiv:2602.13838v3, §2.4 and Theorem 3.5. Work at one point in an
adapted chart (s,z), in the order (base, vertical). A fixed holomorphic input
can be contracted throughout, or the coefficient K can itself be a Hom space.
The conjugate horizontal lift sends a base direction b to (b,H b).
-/

namespace NonlinearHodge.PaperGeometry.CurvatureComponents

variable {B V K : Type*} [AddCommGroup V] [AddCommGroup K]

/-- R_KS in holomorphic-first wedge order: d_s ∧ (dbar z − H dbar s).
The vertical partial is the antiholomorphic derivative in the z variables. -/
def ksBlock (dz : V →+ K) (H : B → V) (x : B × V) : K :=
  dz (x.2 - H x.1)

/-- R_A₁ in holomorphic-first wedge order: the derivative along the
antiholomorphic horizontal lift (b,H b). -/
def a1Block (ds : B → K) (dz : V →+ K) (H : B → V) (x : B × V) : K :=
  ds x.1 + dz (H x.1)

/-- The value of −(R_KS + R_A₁) in the paper's (0,1)-form-with-values-in-Hom
convention. Each holomorphic-first wedge acquires a minus sign on a pair
(antiholomorphic, holomorphic); see `curvature_on_mixed_pair`. -/
def curvature (ds : B → K) (dz : V →+ K) (H : B → V) (x : B × V) : K :=
  -(-ksBlock dz H x + -a1Block ds dz H x)

/-- The adapted-coframe correction cancels the horizontal term. -/
theorem curvature_eq_partials (ds : B → K) (dz : V →+ K) (H : B → V)
    (x : B × V) : curvature ds dz H x = ds x.1 + dz x.2 := by
  simp only [curvature, ksBlock, a1Block, map_sub]
  abel

/-- Recover the full coefficient differential from its two partials. -/
theorem curvature_eq_differential [AddCommGroup B] (d : (B × V) →+ K) (H : B → V) (x : B × V) :
    curvature (fun b => d (b, 0)) (d.comp (AddMonoidHom.inr B V)) H x = d x := by
  rw [curvature_eq_partials]
  change d (x.1, 0) + d (0, x.2) = d x
  rw [← map_add]
  congr 1
  exact Prod.ext (add_zero _) (zero_add _)

/-- In the relatively holomorphic case the vertical antiholomorphic partial
vanishes. The result is the horizontal coefficient of F_D^{1,1}, evaluated
in antiholomorphic-first order as in the local formula of §2.3. -/
theorem curvature_of_relative_holomorphic (ds : B → K) (dz : V →+ K)
    (relative : ∀ v, dz v = 0) (H : B → V) (x : B × V) :
    ksBlock dz H x = 0 ∧ curvature ds dz H x = ds x.1 := by
  exact ⟨relative _, by rw [curvature_eq_partials, relative, add_zero]⟩

section Wedge

variable {R T W A : Type*} [Ring R] [AddCommGroup T] [Module R T]
  [AddCommGroup W] [Module R W]

/-- The alternating extension of a mixed block, evaluated on two vectors
of the split space T ⊕ A. T denotes holomorphic inputs and A antiholomorphic
inputs. When k is linear on A, this is the usual mixed two-form. -/
def holFirstWedge (k : A → (T →ₗ[R] W)) (x y : T × A) : W :=
  k y.2 x.1 - k x.2 y.1

theorem holFirstWedge_swap (k : A → (T →ₗ[R] W)) (x y : T × A) :
    holFirstWedge k y x = -holFirstWedge k x y := by
  simp [holFirstWedge]

theorem holFirstWedge_antihol_hol [Zero A] (k : A → (T →ₗ[R] W)) (a : A) (t : T) :
    holFirstWedge k (0, a) (t, 0) = -(k a t) := by
  simp [holFirstWedge]

/-- Evaluating the actual signed sum of mixed wedges on (anti,hol) gives
the coefficient convention used in `curvature_eq_partials`. -/
theorem curvature_on_mixed_pair [Zero B] (ds : B → (T →ₗ[R] W))
    (dz : V →+ (T →ₗ[R] W)) (H : B → V) (a : B × V) (t : T) :
    -(holFirstWedge (ksBlock dz H) (0, a) (t, 0) +
      holFirstWedge (a1Block ds dz H) (0, a) (t, 0)) =
    curvature ds dz H a t := by
  rw [holFirstWedge_antihol_hol, holFirstWedge_antihol_hol]
  rfl

end Wedge

section Alternating

variable {R T A W : Type*} [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup A] [Module R A]
  [AddCommGroup W] [Module R W]

/-- A bilinear realization of the wedge on the sum of the two types. -/
def mixedForm (k : A →ₗ[R] T →ₗ[R] W) : (T × A) →ₗ[R] (T × A) →ₗ[R] W :=
  LinearMap.mk₂ R (holFirstWedge (R := R) k)
    (by intro x y z; simp [holFirstWedge]; abel)
    (by intro a x y; simp [holFirstWedge, smul_sub])
    (by intro x y z; simp [holFirstWedge]; abel)
    (by intro a x y; simp [holFirstWedge, smul_sub])

/-- In particular the bilinear mixed form is alternating. -/
theorem mixedForm_self (k : A →ₗ[R] T →ₗ[R] W) (x : T × A) : mixedForm k x x = 0 := by
  change k x.2 x.1 - k x.2 x.1 = 0
  exact sub_self _

end Alternating



section Chart

open LocalDolbeault

variable {B V K : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedSpace ℂ K] [IsScalarTower ℝ ℂ K]

/-- Proposition 2.27 in an adapted chart. Take the ∂bar derivatives of an
actual coefficient Γ along the two coordinate slices separately; insert them
in the KS and A₁ components and evaluate −(R_KS + R_A₁) on (anti,hol). -/
noncomputable def coefficientCurvature (Γ : B × V → K) (p : B × V)
    (H : B → V) (v : B × V) : K :=
  curvature (dbar (fun s => Γ (s,p.2)) p.1)
    (dbar (fun z => Γ (p.1,z)) p.2).toLinearMap.toAddMonoidHom H v

/-- The signed component formula equals the antiholomorphic derivative of Γ.
The only regularity used is real differentiability of Γ at the chart point. -/
theorem curvature_eq_dbar {Γ : B × V → K} {p : B × V}
    (hΓ : DifferentiableAt ℝ Γ p) (H : B → V) (v : B × V) :
    coefficientCurvature Γ p H v = dbar Γ p v := by
  rcases p with ⟨b,z⟩
  rw [coefficientCurvature, curvature_eq_partials]
  change dbar (fun s => Γ (s,z)) b v.1 + dbar (fun w => Γ (b,w)) z v.2 = _
  rw [dbar_baseSlice hΓ, dbar_verticalSlice hΓ, ← dbar_eq_base_add_vertical Γ (b,z) v]

/-- Relative holomorphicity of Γ in the fiber forces KS to vanish and
reduces the full curvature to the antiholomorphic derivative in the base
variables. The local formula for F_D¹¹ uses this coefficient. -/
theorem coefficientCurvature_relative {Γ : B × V → K} {p : B × V}
    (hFiber : DifferentiableAt ℂ (fun z => Γ (p.1,z)) p.2) (H : B → V) (v : B × V) :
    ksBlock (dbar (fun z => Γ (p.1,z)) p.2).toLinearMap.toAddMonoidHom H v = 0 ∧
    coefficientCurvature Γ p H v = dbar (fun s => Γ (s,p.2)) p.1 v.1 := by
  apply curvature_of_relative_holomorphic
  intro z
  rw [dbar_eq_zero_of_differentiableAt hFiber]
  rfl


/-- In the same chart, evaluate the adapted coframe φ = dz − Γ ds on a
constant holomorphic vector. Its vertical coordinate is w, and Γ already
denotes the connection coefficient contracted against its base coordinate.
The anti-derivative of the resulting function is −R. This is the local
calculation of ∂bar φ on (anti,hol) in §2.4. -/
theorem dbar_adaptedCoframe {Γ : B × V → K} {p : B × V}
    (hΓ : DifferentiableAt ℝ Γ p) (w : K) (H : B → V) (v : B × V) :
    dbar (fun x => w - Γ x) p v = -coefficientCurvature Γ p H v := by
  rw [curvature_eq_dbar hΓ]
  have h := (hasFDerivAt_const (𝕜 := ℝ) w p).fun_sub hΓ.hasFDerivAt
  unfold dbar
  rw [h.fderiv]
  simp [antiPart_apply, smul_neg, add_comm]

end Chart

end NonlinearHodge.PaperGeometry.CurvatureComponents
