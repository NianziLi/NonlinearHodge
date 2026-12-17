import ComplexFiberBundle.Cohomology.TensorProducts.FramedCotangentDescent

/-! # Contraction on arbitrary base opens, from a holomorphic tangent-frame cover -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
open CategoryTheory TopologicalSpace
open scoped Manifold TensorProduct

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault HolomorphicFrames BaseTangentFrame BaseTangentFrame.HolomorphicOnBase

universe u
variable {X S E B V ι κ : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} {k : Atlas (E := E) (B := B) f U V}
  {T : OpenCover S κ}
  (A : Frames (X := TopCat.of S) T (fun s => TangentSpace 𝓘(ℂ,B) s) B)

structure TangentFrameCover (k : Atlas (E := E) (B := B) f U V) (J : Type u) where
  cover : OpenCover S J
  rank : J → ℕ
  frames : ∀ j, BaseTangentFrame k (cover.U j) (rank j)
  regular : ∀ j, HolomorphicOnBase (frames j) A

namespace TangentFrameCover
variable {A} {J : Type u} (D : TangentFrameCover A k J) (O : Opens S)
local notation "pre" => framePreimage k
local notation "R" => ↥(holomorphicScalars B O)
local notation "forms" => regularSections (E := B) (dualFrames A)
local notation "ΩO" => TangentSheaves.RegularSections.sections forms O
local notation "HomSec" => k.holomorphicSequence.coefficient.sections (pre O)
local notation "VecSec" => k.verticalFields.sections (pre O)

def rankOneSection (q : ΩO) (v : VecSec) : HomSec := by
  let a (x : pre O) := (q.val ⟨f x.val,x.property⟩).smulRight (v.val x)
  refine ⟨a,k.holomorphicSequence.coefficient.locality a ?_⟩
  intro x
  obtain ⟨j,hj⟩ := D.cover.covers (f x.val)
  let W := O ⊓ D.cover.U j
  let hO : W ≤ O := inf_le_left
  let hD : W ≤ D.cover.U j := inf_le_right
  let hX : pre W ≤ pre O := fun _ hy => hO hy
  let qW := (regularSections (E := B) (dualFrames A)).presheaf.map (homOfLE hO).op q
  let vW := k.verticalFields.presheaf.map (homOfLE hX).op v
  let h := (D.regular j).restrict hD
  let s := h.cotangentProjectionFormula (qW ⊗ₜ[holomorphicScalars B W] vW)
  refine ⟨pre W, ⟨x.property,hj⟩, homOfLE hX, ?_⟩
  have he : (fun y : pre W => a ⟨y.val,hX y.property⟩) = s.val := by
    funext y
    apply LinearMap.ext
    intro w
    exact (h.cotangentProjectionFormula_tmul qW vW y w).symm
  exact he.symm ▸ s.property

private def liftBilinear {R' P Q N : Type*} [CommRing R'] [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup N] [Module R' P] [Module R' Q] [Module R' N] (g : P → Q → N)
    (h₁ : ∀ p (q q' : Q), g p (q+q') = g p q + g p q')
    (h₂ : ∀ p (r : R') q, g p (r • q) = r • g p q)
    (h₃ : ∀ p p' q, g (p+p') q = g p q + g p' q)
    (h₄ : ∀ (r : R') p q, g (r • p) q = r • g p q) :
    P ⊗[R'] Q →ₗ[R'] N :=
  TensorProduct.lift {
    toFun := fun p => { toFun := g p, map_add' := h₁ p, map_smul' := h₂ p }
    map_add' := fun p p' => LinearMap.ext (h₃ p p')
    map_smul' := fun r p => LinearMap.ext (h₄ r p) }

/-- Contraction over 𝒪_S(O) exists on every open O, including opens which admit
no single tangent frame. Its formula on pure tensors is intrinsically defined. -/
def contraction : ΩO ⊗[R] VecSec →ₗ[R] HomSec := by
  apply liftBilinear (R' := R) (D.rankOneSection O)
  · intro q v w
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro z
    exact smul_add _ _ _
  · intro q r v
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro z
    exact smul_comm _ _ _
  · intro q p v
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro z
    exact add_smul _ _ _
  · intro r q v
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro z
    exact mul_smul _ _ _

theorem contraction_apply_tmul (q : ΩO) (v : VecSec) (x : pre O)
    (z : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    (D.contraction O (q ⊗ₜ[R] v)).val x z = q.val ⟨f x.val,x.property⟩ z • v.val x := rfl

theorem contraction_eq_of_frame {n : ℕ} {b : BaseTangentFrame k O n} (h : HolomorphicOnBase b A)
    (t : ΩO ⊗[R] VecSec) : D.contraction O t = h.cotangentProjectionFormula t := by
  induction t using TensorProduct.induction_on with
  | zero => exact (D.contraction O).map_zero.trans h.cotangentProjectionFormula.map_zero.symm
  | tmul q v =>
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro z
    rw [h.cotangentProjectionFormula_tmul,D.contraction_apply_tmul]
  | add a b ha hb => rw [(D.contraction O).map_add,h.cotangentProjectionFormula.map_add,ha,hb]

theorem contraction_bijective_of_frame {n : ℕ} {b : BaseTangentFrame k O n}
    (h : HolomorphicOnBase b A) : Function.Bijective (D.contraction O) := by
  have e : ⇑(D.contraction O) = ⇑h.cotangentProjectionFormula :=
    funext (D.contraction_eq_of_frame O h)
  rw [e]
  exact h.cotangentProjectionFormula.bijective

end TangentFrameCover
end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
