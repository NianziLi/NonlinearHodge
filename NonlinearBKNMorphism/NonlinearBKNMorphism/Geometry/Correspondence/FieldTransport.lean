import NonlinearBKNMorphism.Geometry.Correspondence.CoordinateFields
import NonlinearBKNMorphism.Geometry.Correspondence.ProductBox

/-!
# Transport of local fields to the total space

A chart over the fixed model domain relates an actual vector field on
the total space to its constant base projection and its vertical
coefficient. The naturality of the manifold Lie bracket gives the
geometric meaning of the coordinate derivative used in a presentation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

open Filter TopologicalSpace NonlinearHodge.PaperGeometry
open scoped ContDiff Topology

universe u v

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens (B × F)} {x : B × F}

open VectorField Set Global
open scoped Manifold

variable {ι : Type v} {M X : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [TopologicalSpace X] [ChartedSpace M X] [IsManifold 𝓘(ℝ,M) ∞ X]

/-- Product chart maps, restricted to the common open set. The fiber
coordinate model may differ from the original real model. -/
structure ChartFamily (M X : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [TopologicalSpace X] [ChartedSpace M X] (U : Opens (B × F)) (ι : Type v) where
  p : ι → OpenPartialHomeomorph (B × F) X
  mem : ∀ i, (U : Set (B × F)) ⊆ (p i).source
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B × F) 𝓘(ℝ,M) ∞ (p i) (p i).source
  smooth_inv : ∀ i, ContMDiffOn 𝓘(ℝ,M) 𝓘(ℝ,B × F) ∞ (p i).symm (p i).target

def velocity (a : B) (Z : functions U) (t : B × F) : B × F := (a,Z.val t)

theorem velocity_bracket (a b : B) (Z W : ι → functions U) (i : ι) (ht : x ∈ U) :
    lieBracket ℝ (velocity a (Z i)) (velocity b (W i)) x =
      velocity 0 (bracket a b Z W i) x := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) a x).prodMk ((Z i).property.1.diff ht).hasFDerivAt
  have hb := (hasFDerivAt_const (𝕜 := ℝ) b x).prodMk ((W i).property.1.diff ht).hasFDerivAt
  unfold velocity
  simp only [lieBracket_eq,ha.fderiv,hb.fderiv,bracket_val a b Z W i ht]
  exact Prod.ext (sub_zero _) rfl

namespace ChartFamily

variable (c : ChartFamily M X U ι) {i : ι} {t : B × F} (ht : t ∈ U)
    {R T : (x : X) → TangentSpace 𝓘(ℝ,M) x} {a b : B} {Z W : ι → functions U}

/-- Compatibility with actual pointwise derivatives of the charts. -/
def Related (R : (x : X) → TangentSpace 𝓘(ℝ,M) x) (a : B) (Z : ι → functions U) :=
  ∀ i t, t ∈ U → D (B × F) M (c.p i) t (a,(Z i).val t) = R (c.p i t)

section Coordinates
omit [IsManifold 𝓘(ℝ,M) ∞ X]
include ht

theorem forward (i : ι) : ContMDiffAt 𝓘(ℝ,B × F) 𝓘(ℝ,M) ∞ (c.p i) t :=
  (c.smooth i).contMDiffAt ((c.p i).open_source.mem_nhds (c.mem i ht))

theorem inverse (i : ι) : ContMDiffAt 𝓘(ℝ,M) 𝓘(ℝ,B × F) ∞ (c.p i).symm (c.p i t) :=
  (c.smooth_inv i).contMDiffAt ((c.p i).open_target.mem_nhds ((c.p i).map_source (c.mem i ht)))

theorem dq_dp (i : ι) (v : B × F) :
    D M (B × F) (c.p i).symm (c.p i t) (D (B × F) M (c.p i) t v) = v := by
  let p := c.p i
  have eq : p.symm ∘ p =ᶠ[𝓝 t] id :=
    (p.open_source.eventually_mem (c.mem i ht)).mono fun _ h => p.left_inv h
  have e := eq.mfderiv_eq (I := 𝓘(ℝ,B × F)) (I' := 𝓘(ℝ,B × F))
  rw [mfderiv_comp t ((c.inverse ht i).mdifferentiableAt (by simp))
    ((c.forward ht i).mdifferentiableAt (by simp)),mfderiv_id] at e
  exact DFunLike.congr_fun e v

theorem dp_dq (i : ι) (v : M) :
    D (B × F) M (c.p i) t (D M (B × F) (c.p i).symm (c.p i t) v) = v := by
  let p := c.p i
  have hi := p.map_source (c.mem i ht)
  have eq : p ∘ p.symm =ᶠ[𝓝 (p t)] id :=
    (p.open_target.eventually_mem hi).mono fun _ h => p.right_inv h
  have e := eq.mfderiv_eq (I := 𝓘(ℝ,M)) (I' := 𝓘(ℝ,M))
  have hp : MDifferentiableAt 𝓘(ℝ,B × F) 𝓘(ℝ,M) p (p.symm (p t)) := by
    rw [p.left_inv (c.mem i ht)]
    exact (c.forward ht i).mdifferentiableAt (by simp)
  rw [mfderiv_comp (p t) hp ((c.inverse ht i).mdifferentiableAt (by simp)),mfderiv_id] at e
  have h : D (B × F) M p (p.symm (p t)) (D M (B × F) p.symm (p t) v) = v :=
    DFunLike.congr_fun e v
  rwa [p.left_inv (c.mem i ht)] at h

theorem inverse_dq (i : ι) :
    (D M (B × F) (c.p i).symm (c.p i t)).inverse = D (B × F) M (c.p i) t := by
  apply ContinuousLinearMap.inverse_eq
  · exact ContinuousLinearMap.ext (c.dq_dp ht i)
  · exact ContinuousLinearMap.ext (c.dp_dq ht i)

end Coordinates

variable {c}

omit [IsManifold 𝓘(ℝ,M) ∞ X] in
theorem Related.read (h : c.Related R a Z) (i : ι) {t : B × F} (ht : t ∈ U) :
    D M (B × F) (c.p i).symm (c.p i t) (R (c.p i t)) = (a,(Z i).val t) := by
  rw [← h i t ht,c.dq_dp ht i]

omit [IsManifold 𝓘(ℝ,M) ∞ X] in
theorem Related.unique (h : c.Related R a Z) (h' : c.Related R b W) : Z = W := by
  funext i
  apply functions_ext
  intro t ht
  exact congrArg Prod.snd ((h.read i ht).symm.trans (h'.read i ht))

include ht in
omit [IsManifold 𝓘(ℝ,M) ∞ X] in
private theorem Related.pull (h : c.Related R a Z) (i : ι) :
    mpullback 𝓘(ℝ,M) 𝓘(ℝ,B × F) (c.p i).symm (velocity a (Z i)) =ᶠ[𝓝 (c.p i t)] R := by
  let p := c.p i
  have hn : (U : Set (B × F)) ∈ 𝓝 (p.symm (p t)) := by
    rw [p.left_inv (c.mem i ht)]
    exact U.isOpen.mem_nhds ht
  filter_upwards [(c.inverse ht i).continuousAt.preimage_mem_nhds hn,
    p.open_target.mem_nhds (p.map_source (c.mem i ht))] with x hx hs
  have he := c.inverse_dq hx i
  have hv := h i _ hx
  have e : c.p i ((c.p i).symm x) = x := p.right_inv hs
  rw [e] at he hv
  change (D M (B × F) (c.p i).symm x).inverse (velocity a (Z i) ((c.p i).symm x)) = R x
  rw [he]
  exact hv

private theorem velocity_diff (a : B) (Z : functions U) (ht : t ∈ U) :
    MDifferentiableAt 𝓘(ℝ,B × F) (𝓘(ℝ,B × F).prod 𝓘(ℝ,B × F))
      (fun z => (⟨z,velocity a Z z⟩ : TangentBundle 𝓘(ℝ,B × F) (B × F))) t := by
  apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
  have hv : ContDiffAt ℝ ∞ (velocity a Z) t :=
    contDiffAt_const.prodMk (Z.property.1.smooth t ht)
  simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_iff_contDiffAt.mpr hv)

/-- Actual brackets of related fields correspond to the derivative
formula of the vertical coefficient, without a bracket input. -/
theorem Related.lie [CompleteSpace M] [CompleteSpace (B × F)]
    (hr : c.Related R a Z) (hs : c.Related T b W) :
    c.Related (mlieBracket 𝓘(ℝ,M) R T) 0 (bracket a b Z W) := by
  intro i t ht
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold 𝓘(ℝ,M) (minSmoothness ℝ 2) X := by rw [hmin]; infer_instance
  have h := mpullback_mlieBracket (I := 𝓘(ℝ,M)) (I' := 𝓘(ℝ,B × F))
    (f := ⇑(c.p i).symm) (x₀ := c.p i t) (V := velocity a (Z i)) (W := velocity b (W i))
    (by rw [(c.p i).left_inv (c.mem i ht)]; exact velocity_diff _ _ ht)
    (by rw [(c.p i).left_inv (c.mem i ht)]; exact velocity_diff _ _ ht)
    (c.inverse ht i) (by rw [hmin]; simp)
  have h' := h.trans ((hr.pull ht i).mlieBracket_vectorField_eq (hs.pull ht i))
  rw [← h']
  change _ = (D M (B × F) (c.p i).symm (c.p i t)).inverse
    (mlieBracket 𝓘(ℝ,B × F) (velocity a (Z i)) (velocity b (W i)) ((c.p i).symm (c.p i t)))
  rw [c.inverse_dq ht i,(c.p i).left_inv (c.mem i ht)]
  let Y (a : B) (Z : functions U) (z : B × F) : TangentSpace 𝓘(ℝ,B × F) z := velocity a Z z
  have e := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := B × F)
    (V := Y a (Z i)) (W := Y b (W i)) (s := univ)
  rw [lieBracketWithin_univ] at e
  exact congrArg (D (B × F) M (c.p i) t)
    ((velocity_bracket a b Z W i ht).symm.trans (congrFun e t).symm)

section Image

omit [IsManifold 𝓘(ℝ,M) ∞ X]

theorem Related.add (hr : c.Related R a Z) (hs : c.Related T b W) :
    c.Related (R + T) (a+b) (Z+W) := by
  intro i t h
  rw [Pi.add_apply,Submodule.coe_add,Pi.add_apply,← Prod.mk_add_mk,map_add,hr i t h,hs i t h]
  rfl

theorem Related.smul (hr : c.Related R a Z) (r : ℝ) :
    c.Related (r • R) (r • a) (r • Z) := by
  intro i t h
  have he : (r • a,((r • Z) i).val t) = r • (a,(Z i).val t) := rfl
  rw [he,map_smul,hr i t h]
  rfl

variable (c)

/-- Coordinate image of a real space of actual vertical fields. -/
def image (k : Submodule ℝ ((x : X) → TangentSpace 𝓘(ℝ,M) x)) :
    Submodule ℝ (ι → functions U) where
  carrier := {Z | ∃ R ∈ k, c.Related R 0 Z}
  zero_mem' := ⟨0,k.zero_mem,fun i t _ => map_zero (D (B × F) M (c.p i) t)⟩
  add_mem' := by
    rintro _ _ ⟨R,hR,hr⟩ ⟨T,hT,hs⟩
    exact ⟨_,k.add_mem hR hT,by simpa using hr.add hs⟩
  smul_mem' := by
    rintro r _ ⟨R,hR,hr⟩
    exact ⟨_,k.smul_mem r hR,by simpa using hr.smul r⟩

theorem image_mono {k h : Submodule ℝ ((x : X) → TangentSpace 𝓘(ℝ,M) x)}
    (hk : k ≤ h) : c.image k ≤ c.image h := by
  rintro _ ⟨R,hR,hr⟩
  exact ⟨R,hk hR,hr⟩

end Image

variable [CompleteSpace M] [CompleteSpace (B × F)]
    {k h : Submodule ℝ ((x : X) → TangentSpace 𝓘(ℝ,M) x)}

/-- Parallelism of a real field subspace implies the coordinate test. -/
theorem Related.preserves (hr : c.Related R a Z)
    (hp : ∀ T ∈ k, mlieBracket 𝓘(ℝ,M) R T ∈ k) (hW : W ∈ c.image k) :
    bracket a 0 Z W ∈ c.image k := by
  obtain ⟨T,hT,hs⟩ := hW
  exact ⟨_,hp T hT,hr.lie hs⟩

theorem image_closed (hZ : Z ∈ c.image k) (hW : W ∈ c.image k)
    (hk : ∀ R ∈ k, ∀ T ∈ k, mlieBracket 𝓘(ℝ,M) R T ∈ h) :
    bracket 0 0 Z W ∈ c.image h := by
  obtain ⟨R,hR,hr⟩ := hZ
  obtain ⟨T,hT,hs⟩ := hW
  exact ⟨_,hk R hR T hT,hr.lie hs⟩

end ChartFamily

end NonlinearBKNMorphism.Coupling.LocalField
