import NonlinearBKNMorphism.Geometry.Subbundles.OperatorStability

/-!
# The harmonic bundle equations on vectors

The Hitchin equation and covariant closedness are expressed with
endomorphisms acting on the original vector space. Only the real
two-plane spanned by v and Iv is needed for the subbundle criterion.
-/

noncomputable section
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas

open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology InnerProductSpace
open Filter Set Complex Matrix Subbundles.Adapted

variable {B E U Z : Type} {S ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    {A : Atlas B S E ι}

def exteriorAt (X : ι → S → B →L[ℝ] E →L[ℂ] E) (i : ι) (s : S) (v w : B) : E →L[ℂ] E :=
  fderiv ℝ (inBase X i s) (chartAt B s s) v w -
    fderiv ℝ (inBase X i s) (chartAt B s s) w v

def commutator (a b : E →L[ℂ] E) : E →L[ℂ] E := a.comp b - b.comp a

def withAdjoint (M : A.Higgs) (i : ι) (s : S) (v : B) : E →L[ℂ] E :=
  M.form i s v + (M.form i s v).adjoint

structure Equations (L : A.Connection) (M : A.Higgs) : Prop where
  metric : L.Metric
  hitchin : ∀ i s, s ∈ A.baseSet i → ∀ v,
    exteriorAt L.form i s v (I • v) + commutator (L.form i s v) (L.form i s (I • v)) +
      commutator (withAdjoint M i s v) (withAdjoint M i s (I • v)) = 0
  holomorphic : ∀ i s, s ∈ A.baseSet i → ∀ v,
    exteriorAt M.form i s v (I • v) + commutator (L.form i s v) (M.form i s (I • v)) -
      commutator (L.form i s (I • v)) (M.form i s v) = 0

variable (e : OrthonormalBasis (U ⊕ Z) ℂ E)

theorem matrix_commutator (a b : E →L[ℂ] E) :
    matrixOf e (commutator a b) = bracket (matrixOf e a) (matrixOf e b) := by
  rw [commutator,map_sub,matrixOf_comp,matrixOf_comp,bracket]

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]

theorem exterior_matrix (X : ι → S → B →L[ℝ] E →L[ℂ] E) (F : S → B →L[ℝ] Mat U Z)
    {i : ι} {s : S} (hi : s ∈ A.baseSet i)
    (hs : ContDiffAt ℝ ∞ (inBase X i s) (chartAt B s s))
    (he : ∀ t ∈ A.baseSet i, ∀ v, F t v = matrixOf e (X i t v)) (v w : B) :
    exterior F (chartAt B s) (chartAt B s s) v w = matrixOf e (exteriorAt X i s v w) := by
  let c := chartAt B s
  let R := (show (B →L[ℝ] E →L[ℂ] E) →ₗ[ℝ] B →L[ℝ] Mat U Z from
    { toFun := fun N => ((matrixOf e).restrictScalars ℝ).comp N
      map_add' := fun _ _ => ContinuousLinearMap.comp_add _ _ _
      map_smul' := fun a N => by
        apply ContinuousLinearMap.ext
        intro t
        exact map_smul ((matrixOf e).restrictScalars ℝ) a (N t) }).toContinuousLinearMap
  have h : c s ∈ c.target := c.map_source (mem_chart_source _ _)
  have hc : c.symm (c s) ∈ A.baseSet i := by rw [c.left_inv (mem_chart_source _ _)]; exact hi
  have hg : localForm F c =ᶠ[𝓝 (c s)] R ∘ inBase X i s := by
    filter_upwards [c.open_target.eventually_mem h,
      (c.continuousAt_symm h).eventually ((A.isOpen_baseSet _).eventually_mem hc)] with z hz ht
    apply ContinuousLinearMap.ext
    intro a
    change F (c.symm z) (Coupling.Global.D B B c.symm z a) =
      matrixOf e (X i (c.symm z) (fderiv ℝ (chartAt B (c.symm z) ∘ c.symm) z a))
    rw [he _ ht,(base_change s hz).1]
  have hd := hg.fderiv_eq (𝕜 := ℝ)
  erw [fderiv_comp _ R.differentiableAt (hs.differentiableAt (by simp)),R.fderiv] at hd
  erw [exterior,hd,exteriorAt,map_sub]
  rfl

variable {L : A.Connection} {M : A.Higgs}

theorem harmonic (ha : A.UnitaryFrames) (hd : A.Aligned e) (q : Equations L M) :
    (adaptedGauges e L M ha hd).Harmonic := by
  let H := adaptedGauges e L M ha hd
  have hc (i : ι) (s : S) (hi : s ∈ A.baseSet i) (v : B) :
      H.connection i s v = matrixOf e (L.form i s v) :=
    skew_matrixPart e _ (q.metric i s hi) v
  have ht (i : ι) (s : S) (hi : s ∈ A.baseSet i) (v : B) :
      H.field i s v = matrixOf e (M.form i s v) :=
    holomorphic_matrixPart e _ (M.type10 i s hi) v
  have hb (i : ι) (s : S) (hi : s ∈ A.baseSet i) (v : B) :
      Subbundles.Adapted.symm (H.T i s v) = matrixOf e (withAdjoint M i s v) := by
    have he : H.T i s v = matrixOf e (M.form i s v) := ht i s hi v
    rw [he,Subbundles.Adapted.symm,withAdjoint,map_add,matrix_adjoint]
  apply H.harmonic_of_centered
  · intro i s hi v
    have he := congrArg (matrixOf e) (q.hitchin i s hi v)
    rw [map_add,map_add,matrix_commutator,matrix_commutator,map_zero] at he
    rw [Hitchin,← map_smul,← map_smul,hb i s hi,hb i s hi]
    change exterior (H.connection i) (chartAt B s) (chartAt B s s) v (I • v) +
      bracket (H.connection i s v) (H.connection i s (I • v)) + _ = 0
    rw [hc i s hi,hc i s hi,exterior_matrix e L.form _ hi (L.smooth i s hi) (hc i)]
    exact he
  · intro i s hi v
    have he := congrArg (matrixOf e) (q.holomorphic i s hi v)
    rw [map_sub,map_add,matrix_commutator,matrix_commutator,map_zero] at he
    rw [HolomorphicField,← map_smul,← map_smul]
    change exterior (H.field i) (chartAt B s) (chartAt B s s) v (I • v) +
      bracket (H.connection i s v) (H.field i s (I • v)) -
      bracket (H.connection i s (I • v)) (H.field i s v) = 0
    rw [hc i s hi,hc i s hi,ht i s hi,ht i s hi,
      exterior_matrix e M.form _ hi (M.smooth i s hi) (ht i)]
    exact he

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas
