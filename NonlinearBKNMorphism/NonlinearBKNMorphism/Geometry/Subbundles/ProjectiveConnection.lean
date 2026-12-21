import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveRestriction
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorConnection

/-!
# Orthogonal projection of a connection in adapted frames

A vector subbundle defined by a transition-invariant isometric inclusion
inherits the projected connection. Its local gauge and Chern form are
computed from the original connection by compression.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas

open Subbundles Subbundles.Projective537

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} {D : ProjectiveData B S E ι m} {A : Atlas B S E ι}
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {j : G →ₗᵢ[ℂ] E}

section
variable (L : A.Connection)

/-- Recenter a connection form in an actual vector bundle frame. -/
def Connection.centered (i : ι) (s : S) : Gauge B E :=
  fun z => inBase L.form i s (chartAt B s s + z)

def Connection.gaugeAt (s : S) : Gauge B E :=
  L.centered (A.indexAt s) s

def Connection.chernForm (s : S) := firstChern (L.gaugeAt s) 0

omit [FiniteDimensional ℂ E] in
theorem Connection.diff (s : S) : DifferentiableAt ℝ (L.gaugeAt s) 0 := by
  have hd : ContDiffAt ℝ ∞ (inBase L.form (A.indexAt s) s) (chartAt B s s + 0) := by
    rw [add_zero]
    exact L.smooth _ s (A.mem_baseSet_at s)
  exact (hd.differentiableAt (by simp)).comp 0
    ((differentiableAt_const _).add (differentiableAt_id))

end

namespace ProjectiveData.Preserves

variable (h : D.Preserves j)

private theorem compressed_inner (M : E →L[ℂ] E) (x y : G) :
    ⟪x,compress j M y⟫_ℂ = ⟪j x,M (j y)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right j.toContinuousLinearMap _ _

include h

theorem compress_left {i b : ι} {s : S} (hs : s ∈ D.frames.baseSet i ∩ D.frames.baseSet b)
    (M : E →L[ℂ] E) :
    compress j ((D.frames.coordChange i b s).comp M) =
      (h.atlas.coordChange i b s).comp (compress j M) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let x' := h.atlas.coordChange b i s x
  have he : x = h.atlas.coordChange i b s x' := (h.atlas.change_inverse hs.2 hs.1 x).symm
  have hi (v w : G) :
      ⟪h.atlas.coordChange i b s v,h.atlas.coordChange i b s w⟫_ℂ = ⟪v,w⟫_ℂ := by
    rw [← h.unitary.rotation_apply (i := i) (j := b) (s := s) hs.1 hs.2,
      ← h.unitary.rotation_apply (i := i) (j := b) (s := s) hs.1 hs.2,
      LinearIsometryEquiv.inner_map_map]
  rw [he,ContinuousLinearMap.comp_apply,hi,compressed_inner,compressed_inner,
    ContinuousLinearMap.comp_apply]
  have hj : j (h.atlas.coordChange i b s x') = D.frames.coordChange i b s (j x') :=
    h.restrict_eq hs _
  rw [hj,← D.unitary.rotation_apply hs.1 hs.2,← D.unitary.rotation_apply hs.1 hs.2,
    LinearIsometryEquiv.inner_map_map]

theorem compress_right {i b : ι} {s : S} (hs : s ∈ D.frames.baseSet i ∩ D.frames.baseSet b)
    (M : E →L[ℂ] E) :
    compress j (M.comp (D.frames.coordChange i b s)) =
      (compress j M).comp (h.atlas.coordChange i b s) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.comp_apply,compressed_inner,compressed_inner,ContinuousLinearMap.comp_apply,
    show j (h.atlas.coordChange i b s y) = _ from h.restrict_eq hs y]

variable [IsManifold 𝓘(ℝ,B) ∞ S] (L : D.frames.Connection)

set_option maxHeartbeats 500000 in
/-- The connection on the original subbundle, in its own frames. -/
def connection : h.atlas.Connection where
  form i s := (compress j).comp (L.form i s)
  smooth i s hs := by
    change ContDiffAt ℝ ∞ (fun z => (compress j).comp (inBase L.form i s z)) (chartAt B s s)
    exact (contDiffAt_const (c := compress j)).clm_comp (L.smooth i s hs)
  gauge i b s hi hb v := by
    let c := chartAt B s
    let R := D.frames.transition i b s
    have hs : c.symm (c s) ∈ D.frames.baseSet i ∩ D.frames.baseSet b := by
      rw [c.left_inv (mem_chart_source _ _)]
      exact ⟨hi,hb⟩
    have dr : ∀ᶠ z in 𝓝 (c s), DifferentiableAt ℝ R z :=
      (((D.frames.transition_smooth hi hb).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
          fun _ h' => h'.differentiableAt one_ne_zero
    filter_upwards [L.gauge i b s hi hb v,dr,
      (c.continuousAt_symm (c.map_source (mem_chart_source _ _))).eventually
        (((D.frames.isOpen_baseSet i).inter (D.frames.isOpen_baseSet b)).eventually_mem hs)]
      with z he hz hs'
    have hd : fderiv ℝ (h.atlas.transition i b s) z v = compress j (fderiv ℝ R z v) := by
      change fderiv ℝ (compress j ∘ R) z v = _
      rw [fderiv_comp _ (compress j).differentiableAt hz,(compress j).fderiv]
      rfl
    change (compress j (inBase L.form b s z v)).comp (h.atlas.transition i b s z) =
      (h.atlas.transition i b s z).comp (compress j (inBase L.form i s z v)) -
        fderiv ℝ (h.atlas.transition i b s) z v
    rw [hd]
    have eq := congrArg (compress j) he
    rw [map_sub] at eq
    exact (h.compress_right hs' (inBase L.form b s z v)).symm.trans
      (eq.trans (congrArg (fun M => M - compress j (fderiv ℝ R z v))
        (h.compress_left hs' (inBase L.form i s z v))))

theorem gaugeAt_connection (s : S) :
    (h.connection L).gaugeAt s = Projective537.induced (L.gaugeAt s) j := rfl

theorem chernForm_connection (s : S) :
    (h.connection L).chernForm s = firstChern (Projective537.induced (L.gaugeAt s) j) 0 := rfl

end ProjectiveData.Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas
