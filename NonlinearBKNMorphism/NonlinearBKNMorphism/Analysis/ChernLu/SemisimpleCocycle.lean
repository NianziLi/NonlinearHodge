import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.CartanCriterion
import NonlinearBKNMorphism.Geometry.Correspondence.GaugeAdjoint
import NonlinearBKNMorphism.Analysis.ChernLu.ToledoCharacterDegree

/-!
# A primitive for a real scalar two-cocycle on a semisimple Lie algebra

Identify the form with an endomorphism using the Killing form. The
cocycle identity makes this endomorphism a derivation. Its unique
inner generator gives the scalar functional on brackets. For a Lie
group the Lie bracket below is the actual derivative of conjugation.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Coupling.Associated Coupling.Global
open scoped Manifold ContDiff Topology

namespace Semisimple

section Algebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]

open LieAlgebra

theorem exact_cocycle (Ω : LinearMap.BilinForm ℝ L)
    (skew : ∀ x y, Ω x y = -Ω y x)
    (closed : ∀ x y z, Ω ⁅x,y⁆ z + Ω ⁅y,z⁆ x + Ω ⁅z,x⁆ y = 0) :
    ∃! χ : Module.Dual ℝ L, ∀ a b, χ ⁅a,b⁆ = Ω a b := by
  let B := killingForm ℝ L
  have hB : B.Nondegenerate := IsKilling.killingForm_nondegenerate ℝ L
  have hi (x y z : L) : B ⁅x,y⁆ z = B x ⁅y,z⁆ :=
    LieModule.traceForm_apply_lie_apply ℝ L L x y z
  have hj (x y z : L) : B ⁅x,y⁆ z = -B y ⁅x,z⁆ :=
    LieModule.traceForm_apply_lie_apply' ℝ L L x y z
  let e := B.toDual hB
  let D := e.symm.toLinearMap.comp Ω
  have hd (a b : L) : B (D a) b = Ω a b :=
    DFunLike.congr_fun (e.apply_symm_apply (Ω a)) b
  have hder (a b : L) : D ⁅a,b⁆ = ⁅a,D b⁆ - ⁅b,D a⁆ := by
    apply e.injective
    ext c
    change B (D ⁅a,b⁆) c = B (⁅a,D b⁆ - ⁅b,D a⁆) c
    rw [map_sub,LinearMap.sub_apply,hj,hj,hd,hd,hd]
    have hh := closed a b c
    rw [skew ⁅b,c⁆ a,skew ⁅c,a⁆ b,← lie_skew c a,map_neg] at hh
    linarith
  let d : LieDerivation ℝ L L := ⟨D,hder⟩
  obtain ⟨z,hz⟩ := LieDerivation.IsKilling.exists_eq_ad d
  have hz' (x : L) : ⁅z,x⁆ = D x := (lie_skew z x).symm.trans (DFunLike.congr_fun hz x)
  have he (a b : L) : B z ⁅a,b⁆ = Ω a b := by rw [← hi,hz',hd]
  refine ⟨B z,he,?_⟩
  intro χ hχ
  let t := e.symm χ
  have ht : B t = χ := e.apply_symm_apply χ
  have heq (a : L) : ⁅t,a⁆ = ⁅z,a⁆ := by
    apply e.injective
    ext b
    change B ⁅t,a⁆ b = B ⁅z,a⁆ b
    rw [hi,hi,ht,hχ,he]
  rw [← ht]
  ext x
  change killingForm ℝ L t x = killingForm ℝ L z x
  have had : LieAlgebra.ad ℝ L t = LieAlgebra.ad ℝ L z := by
    ext a
    exact heq a
  rw [killingForm_apply_apply,killingForm_apply_apply,had]

end Algebra

section Group

variable (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]

def bracketAux (x : E) : E →L[ℝ] E := -D E E (fun g : G => adjoint E g x) 1

theorem bracketAux_apply (x y : E) : bracketAux G E x y = commutator G x y :=
  (commutator_swap (G := G) x y).symm

def bracket : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := bracketAux G E
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro c
      rw [add_apply,bracketAux_apply,bracketAux_apply,bracketAux_apply]
      exact map_add (D E E (fun g : G => adjoint E g c) 1) a b
    map_smul' := by
      intro r a
      apply ContinuousLinearMap.ext
      intro c
      rw [RingHom.id_apply,smul_apply,bracketAux_apply,bracketAux_apply]
      exact map_smul (D E E (fun g : G => adjoint E g c) 1) r a }

theorem bracket_apply (x y : E) : bracket G E x y = commutator G x y :=
  bracketAux_apply G E x y

theorem bracket_jacobi (a b d : E) :
    bracket G E a (bracket G E b d) =
      bracket G E (bracket G E a b) d + bracket G E b (bracket G E a d) := by
  let c := chartAt E (1:G)
  let p := c 1
  let f := fun (u z : E) => adjoint E (c.symm z) u
  have hu : (1:G) ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm p :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := (1:G))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hu))
  have h₀ (u : E) : f u p = u := by
    unfold f p
    rw [c.left_inv hu,adjoint_one_apply]
  have hf (u : E) : DifferentiableAt ℝ (f u) p := by
    have h := ((smooth_adjoint_apply (K := G) u) (c.symm p)).comp p hc
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have hd (u : E) : fderiv ℝ (f u) p a = bracket G E a u := by
    rw [bracket_apply]
    exact coord_deriv ((smooth_adjoint_apply (K := G) u).mdifferentiable (by simp) 1) a
  let L := bracket G E
  have he : (fun z => L (f b z) (f d z)) = f (L b d) := by
    funext z
    simp only [L,f,bracket_apply,adjoint_commutator]
  have hp := (L.hasFDerivAt.comp p (hf b).hasFDerivAt).clm_apply (hf d).hasFDerivAt
  have h : fderiv ℝ (fun z => L (f b z) (f d z)) p a =
      L (f b p) (fderiv ℝ (f d) p a) + L (fderiv ℝ (f b) p a) (f d p) :=
    DFunLike.congr_fun hp.fderiv a
  rw [he,hd,h₀,h₀,hd,hd,add_comm] at h
  exact h

@[instance_reducible] def tangentRing : LieRing E where
  __ := (inferInstance : AddCommGroup E)
  bracket := fun a b => bracket G E a b
  add_lie a b c := by
    change bracket G E (a+b) c = bracket G E a c + bracket G E b c
    rw [map_add,add_apply]
  lie_add a b c := map_add (bracket G E a) b c
  lie_self a := by
    change bracket G E a a = 0
    rw [bracket_apply]
    have hh : (2:ℝ) • commutator G a a = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (commutator_swap a a)
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  leibniz_lie := bracket_jacobi G E

@[instance_reducible] def tangentAlgebra : letI := tangentRing G E; LieAlgebra ℝ E :=
  letI := tangentRing G E
  { (inferInstance : Module ℝ E) with
    lie_smul := fun t x y => map_smul (bracket G E x) t y }

/-- Semisimplicity of the tangent Lie algebra at the identity of G. -/
def GroupSemisimple : Prop :=
  letI := tangentRing G E
  letI := tangentAlgebra G E
  LieAlgebra.IsSemisimple ℝ E

theorem group_cocycle (hg : GroupSemisimple G E) (Ω : LinearMap.BilinForm ℝ E)
    (hsk : ∀ x y, Ω x y = -Ω y x)
    (hc : ∀ x y z, Ω (commutator G x y) z + Ω (commutator G y z) x +
      Ω (commutator G z x) y = 0) :
    ∃! χ : E →L[ℝ] ℝ, ∀ a b, χ (commutator G a b) = Ω a b := by
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  let _ : LieAlgebra.IsSemisimple ℝ E := hg
  have h (x y : E) : ⁅x,y⁆ = commutator G x y := bracket_apply G E x y
  obtain ⟨χ,hχ,hu⟩ := exact_cocycle Ω hsk (by intro x y z; rw [h,h,h]; exact hc x y z)
  refine ⟨χ.toContinuousLinearMap,?_,?_⟩
  · intro a b
    rw [← h]
    exact hχ a b
  · intro ψ hψ
    have he := hu ψ.toLinearMap (fun a b => by rw [h]; exact hψ a b)
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x

end Group

end Semisimple
end NonlinearBKNMorphism.ChernLu.Normal
