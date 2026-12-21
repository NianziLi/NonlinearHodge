import NonlinearBKNMorphism.Analysis.ChernLu.TangentUnitary
import NonlinearBKNMorphism.Analysis.ChernLu.HomChern

/-!
# Chern–Lu tensors from product coordinates

The local data are the graph, the vertical coefficients of the
horizontal splitting and the Hermitian metric on the vertical tangent
bundle. Covariant derivatives and curvatures will be constructed on
the Hom bundle in orthonormal coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Bochner _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

set_option maxHeartbeats 300000

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Product coordinates around the image of a holomorphic section. -/
structure Graph (E M V : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  domain : M → Set (E × V)
  opened : ∀ p, IsOpen (domain p)
  φ : M → E → V
  H : M → E × V → E →L[ℂ] V
  metric : ∀ p, LocalMetric V (domain p)
  image : ∀ p x, x ∈ (chartAt E p).target → (x, φ p x) ∈ domain p
  hol : ∀ p x, x ∈ (chartAt E p).target → ContDiffAt ℂ ∞ (φ p) x
  smooth : ∀ p z, z ∈ domain p → ContDiffAt ℝ ∞ (H p) z

namespace Graph

variable (g : Graph E M V) (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local notation "U" => Model E
local notation "c" => chartAt E
local notation "T" => unitary Ω hΩ
local notation "B" => unitaryFrame Ω hΩ
local notation "F" => Columns (Index E) V

def u (p : M) (x : E) := (x,g.φ p x)

def Γ (p : M) (j : Index E) (z : E × V) := g.H p z (B p j)

def fiber (p : M) := (g.metric p).J (g.opened p)

def J (p : M) : E → F ≃L[ℂ] F :=
  moving (tangent Ω hΩ p) (g.fiber p ∘ g.u p)

def columns (p : M) : E → F := chartColumns (g.φ p) (g.Γ Ω hΩ p) (B p)

def alpha (p : M) (x : E) : F := g.J Ω hΩ p x (g.columns Ω hΩ p x)

def component (p : M) (j : Index E) : V := g.alpha Ω hΩ p (c p p) j

def vert (p : M) : Coeff (E × V) V := realChern (g.fiber p)

def horizontalPart (p : M) (X : E) (x : E) : F →L[ℝ] F :=
  -(pre (chern (tangent Ω hΩ p) x X)).restrictScalars ℝ

def verticalPart (p : M) (X : E) (x : E) : F →L[ℝ] F :=
  (post (chern (g.fiber p) (g.u p x) (fderiv ℝ (g.u p) x X))).restrictScalars ℝ

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,E) 1 M] in
theorem hol_u {p : M} {x : E} (hx : x ∈ (c p).target) : ContDiffAt ℂ ∞ (g.u p) x :=
  contDiffAt_id.prodMk (g.hol p x hx)

omit [FiniteDimensional ℂ V] in
theorem smooth_Γ {p : M} {x : E} (hx : x ∈ (c p).target) (j : Index E) :
    ContDiffAt ℝ 2 (g.Γ Ω hΩ p j) (x,g.φ p x) := by
  let L : (E →L[ℂ] V) →L[ℝ] V := (ContinuousLinearMap.apply ℂ V (B p j)).restrictScalars ℝ
  exact (L.contDiff.contDiffAt.comp _ (g.smooth p _ (g.image p x hx))).of_le (by simp)

theorem smooth_J {p : M} {x : E} (hx : x ∈ (c p).target) :
    ContDiffAt ℝ ∞ (Chern.realMatrix (g.J Ω hΩ p)) x := by
    have hd := ((g.metric p).regular (g.opened p) _ (g.image p x hx)).comp x
      ((g.hol_u hx).restrict_scalars ℝ)
    exact smooth_moving (A := tangent Ω hΩ p) (D := g.fiber p ∘ g.u p)
      (tangent_smooth Ω hΩ p x hx) hd

omit [IsManifold 𝓘(ℂ,E) 1 M] in
theorem smooth_vert {p : M} {x : E} (hx : x ∈ (c p).target) :
    ContDiffAt ℝ ∞ (g.vert p) (g.u p x) :=
  smooth_realChern _ ((g.metric p).regular (g.opened p) _ (g.image p x hx))

theorem horizontal_smooth {p : M} {x : E} (hx : x ∈ (c p).target) (X : E) :
    ContDiffAt ℝ ∞ (horizontalPart (V := V) Ω hΩ p X) x := by
  have ha := (smooth_chern _ (tangent_smooth Ω hΩ p x hx)).clm_apply (contDiffAt_const («c» := X))
  exact (map_form (pre (ι := Index E) (V := V)) ha).neg

omit [IsManifold 𝓘(ℂ,E) 1 M] in
theorem vertical_smooth {p : M} {x : E} (hx : x ∈ (c p).target) (X : E) :
    ContDiffAt ℝ ∞ (g.verticalPart p X) x := by
  have hu := (g.hol_u hx).restrict_scalars ℝ
  have hd := (hu.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const («c» := X))
  have ha := (smooth_chern _ ((g.metric p).regular (g.opened p) _ (g.image p x hx))).comp x hu
  exact map_form (post (ι := Index E) (V := V)) (ha.clm_apply hd)

omit [IsManifold 𝓘(ℂ,E) 1 M] in
theorem vertical_apply (p : M) (X x : E) (a : F) (j : Index E) :
    g.verticalPart p X x a j = pull (g.vert p) (g.u p) X x (a j) :=
  post_apply (chern (g.fiber p) (g.u p x) (fderiv ℝ (g.u p) x X)) a j

theorem factors_commute (p : M) (X Y x : E) (a : F) :
    horizontalPart Ω hΩ p X x (g.verticalPart p Y x a) =
      g.verticalPart p Y x (horizontalPart Ω hΩ p X x a) := by
  unfold horizontalPart
  rw [_root_.neg_apply, _root_.neg_apply, map_neg]
  exact congrArg Neg.neg (commute (chern (tangent Ω hΩ p) x X)
    (chern (g.fiber p) (g.u p x) (fderiv ℝ (g.u p) x Y)) a)

theorem at_tensor {p : M} {x : E} (hx : x ∈ (c p).target) :
    Chern.At (g.J Ω hΩ p)
      (fun X a => horizontalPart Ω hΩ p X x a + g.verticalPart p X x a) x := by
  have hd := chern_at _ ((g.metric p).regular (g.opened p) _ (g.image p x hx))
  have hc := pull_at (u := g.u p) hd ((g.hol_u hx).differentiableAt (by simp))
  exact induced_at (P := fun X => chern (tangent Ω hΩ p) x X)
    (Q := fun X => chern (g.fiber p) (g.u p x) (fderiv ℝ (g.u p) x X))
    (chern_at _ (tangent_smooth Ω hΩ p x hx)) hc
    ((g.smooth_J Ω hΩ hx).differentiableAt (by simp))

/-- Only the descent of the scalar norm is needed to package the two
factor connections into a relative frame. -/
def NormGerm : Prop := ∀ p, Schwarz.energy (g.component Ω hΩ) ∘ (c p).symm =ᶠ[𝓝 (c p p)]
  fun x => ‖g.alpha Ω hΩ p x‖ ^ 2

def frame (hn : g.NormGerm Ω hΩ) (p : M) : Frame (B) (g.component Ω hΩ) p (E × V) :=
  let hx := (c p).map_source (mem_chart_source E p)
  { u := g.u p
    G := g.vert p
    a := g.alpha Ω hΩ p
    P i := horizontalPart Ω hΩ p (B p i)
    Q i := horizontalPart Ω hΩ p (I • B p i)
    C i := g.verticalPart p (B p i)
    D i := g.verticalPart p (I • B p i)
    hu := ((g.hol_u hx).restrict_scalars ℝ).of_le (by simp)
    hG := (g.smooth_vert hx).differentiableAt (by simp)
    columns := fun _ => rfl
    localNorm := hn p
    hP := fun i => (horizontal_smooth Ω hΩ hx (B p i)).differentiableAt (by simp)
    hQ := fun i => (horizontal_smooth Ω hΩ hx (I • B p i)).differentiableAt (by simp)
    hC := fun i => (g.vertical_smooth hx (B p i)).differentiableAt (by simp)
    hD := fun i => (g.vertical_smooth hx (I • B p i)).differentiableAt (by simp)
    PD := fun _ => g.factors_commute Ω hΩ p _ _ _
    QC := fun _ => g.factors_commute Ω hΩ p _ _ _
    colX := fun _ => Eventually.of_forall (fun _ => g.vertical_apply p _ _)
    colY := fun _ => Eventually.of_forall (fun _ => g.vertical_apply p _ _) }

theorem frame_chern (hn : g.NormGerm Ω hΩ) {p : M} {x : E} (hx : x ∈ (c p).target) :
    (g.frame Ω hΩ hn p).ChernAt (g.J Ω hΩ p) x := by
  have ht := g.at_tensor Ω hΩ hx
  exact ⟨(g.smooth_J Ω hΩ hx).of_le (by simp),
    fun i => ht.metric (B p i), fun i => ht.metric (I • B p i), fun i => ht.hol (B p i)⟩

end Graph
end NonlinearBKNMorphism.ChernLu.HomChart

