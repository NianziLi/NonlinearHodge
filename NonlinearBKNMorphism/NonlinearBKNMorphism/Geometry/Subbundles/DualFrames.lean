import NonlinearBKNMorphism.Geometry.Subbundles.VectorLineDegree

/-!
# The tautological line in a projectivized vector bundle

The first homogeneous coordinate fixes a nonzero local section of the
tautological line. Applying the vector bundle transition to this section
and taking the new homogeneous coordinate gives the scalar cocycle.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations
open Subbundles.Projective537

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S]
    [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local notation "X₀" => B × Model m
local notation "δ" => Coupling.Global.D

set_option maxHeartbeats 650000


def frameIndex (a : D.Space) := D.frames.indexAt (D.proj a)

def lineFrame (a : D.Space) : D.Space → E :=
  AffineLines.realize (D.preferred a) ∘ D.coordinate (D.frameIndex a) (D.preferred a)

def inFrame (a : D.Space) := (chartAt X₀ a).source

theorem frame_mem {a x : D.Space} (hx : x ∈ D.inFrame a) :
    D.proj x ∈ D.frames.baseSet (D.frameIndex a) := hx.1

theorem frame_ray {a x : D.Space} (hx : x ∈ D.inFrame a) :
    (D.product (D.frameIndex a) x).2 ∈ (affineChart (D.preferred a)).source := hx.2.2

theorem frame_nonzero (a x : D.Space) : D.lineFrame a x ≠ 0 :=
  frame_ne_zero _ _

theorem frame_smooth [IsManifold 𝓘(ℝ,B) ∞ S] {a x : D.Space} (hx : x ∈ D.inFrame a) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (D.lineFrame a) x :=
  (((AffineLines.realize_smooth (D.preferred a)).restrict_scalars ℝ).contDiffAt.contMDiffAt).comp
    x (D.smooth_coord _ _ (D.frame_mem hx) (D.frame_ray hx))

theorem frame_reads {a x : D.Space} (hx : x ∈ D.inFrame a) :
    (D.product (D.frameIndex a) x).2 =
      Projectivization.mk ℂ (D.lineFrame a x) (D.frame_nonzero _ _) :=
  ((affineChart (D.preferred a)).left_inv (D.frame_ray hx)).symm

/-- The section of the tautological line expressed in another vector bundle frame. -/
def translate (a : D.Space) (i : ι) (x : D.Space) :=
  D.frames.coordChange (D.frameIndex a) i (D.proj x) (D.lineFrame a x)

theorem translate_smooth [IsManifold 𝓘(ℝ,B) ∞ S] {a x : D.Space} {i : ι} (hx : x ∈ D.inFrame a)
    (hi : D.proj x ∈ D.frames.baseSet i) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (D.translate a i) x := by
  let G := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have h := (D.frames.change_smooth (D.frame_mem hx) hi).comp x (D.smooth_proj x)
  exact (G.contDiff.contDiffAt.contMDiffAt.comp x h).clm_apply (D.frame_smooth hx)

theorem translate_reads {a x : D.Space} {i : ι} (hx : x ∈ D.inFrame a)
    (hi : D.proj x ∈ D.frames.baseSet i) :
    ∃ h : D.translate a i x ≠ 0, (D.product i x).2 =
      Projectivization.mk ℂ (D.translate a i x) h := by
  have ha := D.frame_mem hx
  have he : (D.product i x).2 =
      D.unitary.lineChange (D.frameIndex a) i (D.proj x) (D.product (D.frameIndex a) x).2 :=
    (D.unitary.lineChange_comp (D.frames.mem_baseSet_at _) ha hi (D.ray x)).symm
  rw [he,D.frame_reads hx]
  exact D.unitary.lineChange_mk ha hi _ (D.frame_nonzero _ _)

def scale (a b : D.Space) (x : D.Space) : ℂ :=
  index (D.preferred b) (D.translate a (D.frameIndex b) x)

theorem scale_ne_zero {a b x : D.Space} (ha : x ∈ D.inFrame a) (hb : x ∈ D.inFrame b) :
    D.scale a b x ≠ 0 := by
  obtain ⟨hne,he⟩ := D.translate_reads ha (D.frame_mem hb)
  exact (chart_source _ _ hne).mp (he ▸ D.frame_ray hb)

theorem scale_smooth [IsManifold 𝓘(ℝ,B) ∞ S] {a b x : D.Space} (ha : x ∈ D.inFrame a) (hb : x ∈ D.inFrame b) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,ℂ) ∞ (D.scale a b) x :=
  ((index_smooth (D.preferred b)).restrict_scalars ℝ).contDiffAt.contMDiffAt.comp x
    (D.translate_smooth ha (D.frame_mem hb))

theorem translate_eq_smul {a b x : D.Space} (ha : x ∈ D.inFrame a) (hb : x ∈ D.inFrame b) :
    D.translate a (D.frameIndex b) x = D.scale a b x • D.lineFrame b x := by
  obtain ⟨hne,he⟩ := D.translate_reads ha (D.frame_mem hb)
  have hr : D.lineFrame b x = (D.scale a b x)⁻¹ • D.translate a (D.frameIndex b) x := by
    unfold lineFrame coordinate
    rw [Function.comp_apply,he,chart_read]
    exact ratio_lift _ _ (D.scale_ne_zero ha hb)
  rw [hr, smul_inv_smul₀ (D.scale_ne_zero ha hb)]

theorem scale_cocycle {a b c x : D.Space}
    (ha : x ∈ D.inFrame a) (hb : x ∈ D.inFrame b) (hc : x ∈ D.inFrame c) :
    D.scale a b x * D.scale b c x = D.scale a c x := by
  apply smul_left_injective ℂ (D.frame_nonzero c x)
  dsimp only
  rw [mul_smul,← D.translate_eq_smul hb hc,← D.translate_eq_smul ha hc]
  change D.scale a b x • D.frames.coordChange _ _ _ (D.lineFrame b x) = _
  rw [← map_smul,← D.translate_eq_smul ha hb]
  exact D.frames.coordChange_comp _ _ _ _
    ⟨⟨D.frame_mem ha,D.frame_mem hb⟩,D.frame_mem hc⟩ (D.lineFrame a x)

theorem scale_self {a x : D.Space} (ha : x ∈ D.inFrame a) : D.scale a a x = 1 := by
  apply smul_left_injective ℂ (D.frame_nonzero a x)
  dsimp only
  rw [one_smul,← D.translate_eq_smul ha ha]
  exact D.frames.coordChange_self _ _ (D.frame_mem ha) _

variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- Multiplication in the one-dimensional dual frame. -/
def scalarEnd : ℂ →L[ℝ] ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)).restrictScalars ℝ

private theorem transfer_smooth {a b x : D.Space} (ha : x ∈ D.inFrame a) (hb : x ∈ D.inFrame b) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,ℂ →L[ℂ] ℂ) ∞ (fun y => scalarEnd (D.scale b a y)) x :=
  scalarEnd.contDiff.contDiffAt.contMDiffAt.comp x (D.scale_smooth hb ha)

/-- The bundle O(1) has inverse tautological transition functions. -/
def dualBundle : Atlas X₀ D.Space ℂ D.Space where
  baseSet := D.inFrame
  isOpen_baseSet a := (chartAt X₀ a).open_source
  indexAt := id
  mem_baseSet_at := mem_chart_source X₀
  coordChange a b x := scalarEnd (D.scale b a x)
  coordChange_self a x ha v := by
    change D.scale a a x * v = v
    rw [D.scale_self ha, one_mul]
  continuousOn_coordChange _ _ _ h :=
    (D.transfer_smooth h.1 h.2).continuousAt.continuousWithinAt
  coordChange_comp a b c x h v := by
    change D.scale c b x * (D.scale b a x * v) = D.scale c a x * v
    rw [← mul_assoc,D.scale_cocycle h.2 h.1.2 h.1.1]
  smooth _ _ _ h := (D.transfer_smooth h.1 h.2).contMDiffWithinAt

theorem dual_change {a b x : D.Space} (ha : x ∈ D.inFrame a) (hb : x ∈ D.inFrame b) (v : ℂ) :
    D.dualBundle.coordChange a b x v * D.scale a b x = v := by
  change D.scale b a x * v * D.scale a b x = v
  rw [mul_right_comm,D.scale_cocycle hb ha hb,D.scale_self hb,one_mul]

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
