import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorAtlas
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveImage
import NonlinearBKNMorphism.Geometry.Subbundles.AffineLines

/-!
# Projectivization of a complex vector bundle in unitary frames

Projectivizing the actual linear coordinate changes gives a fibre bundle
core. Its fibres are the lines in the original fibres, expressed in the
same preferred frames. The projective transition law follows from the
vector bundle cocycle.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective

variable {B S E ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Atlas B S E ι} {s : S} {i j : ι} {m : ℕ}

def UnitaryFrames (A : Atlas B S E ι) : Prop :=
  ∀ i j s, s ∈ A.baseSet i ∩ A.baseSet j → ∀ v, ‖A.coordChange i j s v‖ = ‖v‖

namespace UnitaryFrames

variable (U : A.UnitaryFrames)

def rotation (i j : ι) (s : S) : E ≃ₗᵢ[ℂ] E := by
  classical
  exact if h : s ∈ A.baseSet i ∩ A.baseSet j then
    { toLinearEquiv := (ContinuousLinearEquiv.equivOfInverse
        (A.coordChange i j s) (A.coordChange j i s)
        (A.change_inverse h.1 h.2) (A.change_inverse h.2 h.1)).toLinearEquiv
      norm_map' := U i j s h }
  else LinearIsometryEquiv.refl ℂ E

theorem rotation_apply (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : E) :
    U.rotation i j s v = A.coordChange i j s v := by
  classical
  rw [rotation,dite_eq_left (show s ∈ A.baseSet i ∩ A.baseSet j from ⟨hi,hj⟩)]
  rfl

def lineChange (i j : ι) (s : S) : ℙ ℂ E → ℙ ℂ E :=
  projectiveMap (U.rotation i j s).toLinearIsometry

theorem lineChange_mk (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j)
    (v : E) (hv : v ≠ 0) :
    ∃ h : A.coordChange i j s v ≠ 0,
      U.lineChange i j s (Projectivization.mk ℂ v hv) =
        Projectivization.mk ℂ (A.coordChange i j s v) h := by
  rw [← U.rotation_apply hi hj]
  exact ⟨(map_ne_zero_iff _ (U.rotation i j s).injective).mpr hv,rfl⟩

theorem lineChange_self (hi : s ∈ A.baseSet i) (p : ℙ ℂ E) : U.lineChange i i s p = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨_,h⟩ := U.lineChange_mk hi hi v hv
    simpa only [A.coordChange_self i s hi] using h

theorem lineChange_comp {k : ι} (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j)
    (hk : s ∈ A.baseSet k) (p : ℙ ℂ E) :
    U.lineChange j k s (U.lineChange i j s p) = U.lineChange i k s p := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨hv',h⟩ := U.lineChange_mk hi hj v hv
    obtain ⟨_,h'⟩ := U.lineChange_mk hj hk _ hv'
    obtain ⟨_,h''⟩ := U.lineChange_mk hi hk v hv
    rw [h,h',h'']
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨1,by rw [one_smul];exact (A.coordChange_comp i j k s ⟨⟨hi,hj⟩,hk⟩ v).symm⟩

variable [FiniteDimensional ℂ E]

theorem lineChange_continuous (hr : Module.finrank ℂ E = m+1)
    {p : S × ℙ ℂ E} (hi : p.1 ∈ A.baseSet i) (hj : p.1 ∈ A.baseSet j) :
    ContinuousAt (fun q : S × ℙ ℂ E => U.lineChange i j q.1 q.2) p := by
  obtain ⟨e,he⟩ := chart_cover hr p.2
  let a := affineChart e
  let r := AffineLines.realize e
  let f := fun q : S × ℙ ℂ E => U.rotation i j q.1 (r (a q.2))
  have hq : ContinuousAt (fun q : S × ℙ ℂ E => r (a q.2)) p :=
    (AffineLines.realize_smooth e).continuous.continuousAt.comp
      ((a.continuousAt he).comp continuousAt_snd)
  have h : ContinuousAt f p := by
    apply (((A.change_smooth hi hj).continuousAt.comp continuousAt_fst).clm_apply hq).congr
    filter_upwards [continuousAt_fst.eventually
      (((A.isOpen_baseSet i).inter (A.isOpen_baseSet j)).eventually_mem
        (show p.1 ∈ A.baseSet i ∩ A.baseSet j from ⟨hi,hj⟩))] with q hq
    exact (U.rotation_apply hq.1 hq.2 _).symm
  have hn (q : S × ℙ ℂ E) : f q ≠ 0 :=
    (map_ne_zero_iff _ (U.rotation i j q.1).injective).mpr
      ((map_ne_zero_iff e e.injective).mpr (representative_ne_zero _))
  have hh : ContinuousAt (fun q => (⟨f q,hn q⟩ : {v : E // v ≠ 0})) p :=
    tendsto_subtype_rng.mpr h
  have ht : ContinuousAt (fun q => Projectivization.mk ℂ (f q) (hn q)) p :=
    Projectivization.continuous_mk'.continuousAt.comp hh
  apply ht.congr
  filter_upwards [continuousAt_snd.eventually (a.open_source.eventually_mem he)] with q hq
  exact congrArg (U.lineChange i j q.1) (a.left_inv hq)

def core (hr : Module.finrank ℂ E = m+1) : FiberBundleCore ι S (ℙ ℂ E) where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.mem_baseSet_at
  coordChange := U.lineChange
  coordChange_self _ _ := U.lineChange_self
  continuousOn_coordChange _ _ p h := (U.lineChange_continuous hr (p := p) h.1.1 h.1.2).continuousWithinAt
  coordChange_comp _ _ _ _ h := U.lineChange_comp h.1.1 h.1.2 h.2

end UnitaryFrames
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas
