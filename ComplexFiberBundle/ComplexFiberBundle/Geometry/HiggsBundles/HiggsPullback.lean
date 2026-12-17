import ComplexFiberBundle.Topology.Coverings.HolomorphicCoverAtlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Pulling nonlinear Higgs fields back to a holomorphic covering -/

noncomputable section
open Set Filter Bundle VectorField
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HiggsMorphisms

universe u
local notation "J(" X ")" => 𝓘(ℂ,ComplexManifold.model X)

variable {A B : ComplexManifold.{u}} {f : A.carrier → B.carrier}

theorem mfderiv_invertible_of_localDiffeomorphAt {a : A.carrier}
    (hf : IsLocalDiffeomorphAt J(A) J(B) ⊤ f a) :
    (mfderiv J(A) J(B) f a).IsInvertible := by
  exact hf.isInvertible_mfderiv (by simp)

private theorem inverse_mfderiv_of_section {a : A.carrier}
    (hf : IsLocalDiffeomorphAt J(A) J(B) ⊤ f a) (s : B.carrier → A.carrier)
    (hs : MDifferentiableAt J(B) J(A) s (f a)) (e : s (f a) = a)
    (hr : f ∘ s =ᶠ[𝓝 (f a)] id) :
    (mfderiv J(A) J(B) f a).inverse = mfderiv J(B) J(A) s (f a) := by
  have r := hr.mfderiv_eq (I := J(B)) (I' := J(B))
  have df : MDifferentiableAt J(A) J(B) f (s (f a)) := by
    rw [e]
    exact hf.mdifferentiableAt (by simp)
  rw [mfderiv_comp (f a) df hs,e,mfderiv_id] at r
  ext v
  apply (mfderiv_invertible_of_localDiffeomorphAt hf).inverse_apply_eq.mpr
  exact (congrArg (fun h : B.model →L[ℂ] B.model => h v) r).symm

private theorem tangentMap_holomorphicAt (U : Set A.carrier) (hU : IsOpen U)
    (hf : ContMDiffOn J(A) J(B) ⊤ f U) (v : TangentBundle J(A) A.carrier) (hv : v.proj ∈ U) :
    MDifferentiableAt J(A).tangent J(B).tangent (tangentMap J(A) J(B) f) v := by
  have ho : IsOpen (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle J(A) A.carrier)) :=
    hU.preimage (FiberBundle.continuous_proj _ _)
  have ht := (((hf.contMDiffOn_tangentMapWithin (m := 1) le_top hU.uniqueMDiffOn) v hv).contMDiffAt
    (ho.mem_nhds hv)).mdifferentiableAt one_ne_zero
  apply ht.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hv] with w hw
  change (⟨f w.proj,mfderiv J(A) J(B) f w.proj w.2⟩ : TangentBundle J(B) B.carrier) =
    ⟨f w.proj,mfderivWithin J(A) J(B) f U w.proj w.2⟩
  rw [mfderivWithin_of_isOpen hU hw]

/-- A field on the covering base becomes a holomorphic field downstairs
on a neighborhood where the chosen local inverse remains in its domain. -/
private theorem pushField_holomorphic (h : IsLocalDiffeomorph J(A) J(B) ⊤ f) (a : A.carrier)
    (O : Set A.carrier) (hO : IsOpen O) (ha : a ∈ O)
    (V : Field A) (hV : MDifferentiableOn J(A) J(A).tangent
      (fun x => (⟨x,V x⟩ : TangentBundle J(A) A.carrier)) O) :
    ∃ W : Set B.carrier, IsOpen W ∧ f a ∈ W ∧
      MDifferentiableOn J(B) J(B).tangent
        (fun y => (⟨y,mfderiv J(A) J(B) f ((h a).localInverse y) (V ((h a).localInverse y))⟩ :
          TangentBundle J(B) B.carrier)) W := by
  let s := (h a).localInverse
  let W := s.source ∩ s ⁻¹' O
  have hopen : IsOpen W := s.toOpenPartialHomeomorph.isOpen_inter_preimage hO
  refine ⟨W,hopen,⟨(h a).localInverse_mem_source,?_⟩,?_⟩
  · change (h a).localInverse (f a) ∈ O
    rwa [(h a).localInverse_left_inv (h a).localInverse_mem_target]
  · intro y hy
    have hyS : y ∈ s.source := hy.1
    have hs := (s.contMDiffOn_toFun _ hyS).contMDiffAt (s.open_source.mem_nhds hyS)
    have hv := (hV _ hy.2).mdifferentiableAt (hO.mem_nhds hy.2)
    have t : ContMDiff J(A).tangent J(B).tangent 1 (tangentMap J(A) J(B) f) :=
      (h.contMDiff).contMDiff_tangentMap le_top
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply ((t.mdifferentiableAt one_ne_zero).comp y (hv.comp y (hs.mdifferentiableAt (by simp)))).congr_of_eventuallyEq
    filter_upwards [s.open_source.mem_nhds hyS] with z hz
    apply Bundle.TotalSpace.ext
    · exact ((h a).localInverse_right_inv hz).symm
    · rfl

private theorem pullField_holomorphicAt (hq : IsLocalDiffeomorph J(A) J(B) ⊤ f)
    (a : A.carrier) (V : Field B)
    (hV : MDifferentiableAt J(B) J(B).tangent
      (fun y => (⟨y,V y⟩ : TangentBundle J(B) B.carrier)) (f a)) :
    MDifferentiableAt J(A) J(A).tangent
      (fun z => (⟨z,mpullback J(A) J(B) f V z⟩ : TangentBundle J(A) A.carrier)) a := by
  let s := (hq a).localInverse
  let W (y : B.carrier) := (⟨y,V y⟩ : TangentBundle J(B) B.carrier)
  have hq' := (hq a).mdifferentiableAt (by simp)
  have ht := tangentMap_holomorphicAt s.source s.open_source s.contMDiffOn_toFun (W (f a))
    (hq a).localInverse_mem_source
  apply (ht.comp a (hV.comp a hq')).congr_of_eventuallyEq
  filter_upwards [s.open_target.mem_nhds (hq a).localInverse_mem_target,
    hq'.continuousAt.eventually_mem (s.open_source.mem_nhds (hq a).localInverse_mem_source)] with z hz hz'
  have hleft := (hq a).localInverse_left_inv hz
  apply Bundle.TotalSpace.ext
  · exact hleft.symm
  · apply heq_of_eq
    change (mfderiv J(A) J(B) f z).inverse (V (f z)) =
      mfderiv J(B) J(A) s (f z) (V (f z))
    have hs := (s.contMDiffOn_toFun _ hz').contMDiffAt (s.open_source.mem_nhds hz')
    have r : f ∘ s =ᶠ[𝓝 (f z)] id := by
      filter_upwards [s.open_source.mem_nhds hz'] with t ht'
      exact (hq a).localInverse_right_inv ht'
    rw [inverse_mfderiv_of_section (hq z) s (hs.mdifferentiableAt (by simp)) hleft r]
    rfl

variable {S T : ComplexManifold.{u}} (X : Object S) (M : ComplexManifold.{u})
variable (p : T.carrier → S.carrier) (q : M.carrier → X.total.carrier)
variable (proj : ComplexManifold.HolomorphicMap M T)

/-- The field induced by the vertical tangent lift through the covering. -/
def pulledTheta (x : M.carrier) : T.model →L[ℂ] M.model :=
  (mfderiv J(M) J(X.total) q x).inverse.comp
    ((X.theta (q x)).comp (mfderiv J(T) J(S) p (proj x)))

theorem pulledTheta_map (hq : IsLocalDiffeomorph J(M) J(X.total) ⊤ q) (x : M.carrier) (b : T.model) :
    mfderiv J(M) J(X.total) q x (pulledTheta X M p q proj x b) =
      X.theta (q x) (mfderiv J(T) J(S) p (proj x) b) := by
  let D := mfderiv J(M) J(X.total) q x
  have hinv := mfderiv_invertible_of_localDiffeomorphAt (hq x)
  obtain ⟨d,hd⟩ := hinv
  change D (D.inverse _) = _
  change ↑d = D at hd
  rw [← hd,ContinuousLinearMap.inverse_equiv]
  exact d.apply_symm_apply _

variable (hp : IsLocalDiffeomorph J(T) J(S) ⊤ p)
variable (hq : IsLocalDiffeomorph J(M) J(X.total) ⊤ q)
variable (over : ∀ x, X.projection (q x) = p (proj x))

private theorem cover_square_derivatives
    (hp : IsLocalDiffeomorph J(T) J(S) ⊤ p)
    (hq : IsLocalDiffeomorph J(M) J(X.total) ⊤ q)
    (over : ∀ x, X.projection (q x) = p (proj x)) (x : M.carrier) :
    (mfderiv J(X.total) J(S) X.projection (q x)).comp (mfderiv J(M) J(X.total) q x) =
      (mfderiv J(T) J(S) p (proj x)).comp (mfderiv J(M) J(T) proj x) := by
  have e : X.projection ∘ q = p ∘ proj := funext over
  have h := mfderiv_comp x (X.projection.holomorphic _) ((hq x).mdifferentiableAt (by simp))
  rw [e, mfderiv_comp x ((hp (proj x)).mdifferentiableAt (by simp)) (proj.holomorphic x)] at h
  exact h.symm

private theorem pulledField_localTest
    (hp : IsLocalDiffeomorph J(T) J(S) ⊤ p)
    (over : ∀ x, X.projection (q x) = p (proj x)) (x : M.carrier) (O : Set T.carrier) (hO : IsOpen O)
    (hx : proj x ∈ O) (v : Field T) (hv : MDifferentiableOn J(T) J(T).tangent
      (fun t => (⟨t,v t⟩ : TangentBundle J(T) T.carrier)) O) :
    ∃ (w : Field S) (W : Set S.carrier), IsOpen W ∧ X.projection (q x) ∈ W ∧
      MDifferentiableOn J(S) J(S).tangent (fun s => (⟨s,w s⟩ : TangentBundle J(S) S.carrier)) W ∧
      (fun z => pulledTheta X M p q proj z (v (proj z))) =ᶠ[𝓝 x]
        mpullback J(M) J(X.total) q (fun y => X.theta y (w (X.projection y))) := by
  let s := (hp (proj x)).localInverse
  let w (b : S.carrier) := mfderiv J(T) J(S) p (s b) (v (s b))
  obtain ⟨W,hW,hw,hv'⟩ := pushField_holomorphic hp (proj x) O hO hx v hv
  refine ⟨w,W,hW,(over x).symm ▸ hw,hv',?_⟩
  filter_upwards [(proj.holomorphic x).continuousAt.eventually_mem
    (s.open_target.mem_nhds (hp (proj x)).localInverse_mem_target)] with z hz
  have hs : s (p (proj z)) = proj z := (hp (proj x)).localInverse_left_inv hz
  change pulledTheta X M p q proj z (v (proj z)) =
    (mfderiv J(M) J(X.total) q z).inverse (X.theta (q z) (w (X.projection (q z))))
  rw [over z]
  unfold w
  rw [hs]
  rfl

/-- Pullback on the covering square using the actual tangent maps. The
verticality, holomorphy and bracket equations follow from those downstairs. -/
def pullbackCover (onto : Function.Surjective proj) : Object T where
  total := M
  projection := proj
  surj := onto
  submersive x := by
    intro b
    obtain ⟨u,hu⟩ := X.submersive (q x) (mfderiv J(T) J(S) p (proj x) b)
    obtain ⟨d,hd⟩ := mfderiv_invertible_of_localDiffeomorphAt (hq x)
    obtain ⟨v,hv⟩ : ∃ v, mfderiv J(M) J(X.total) q x v = u := by
      rw [← hd]
      exact d.surjective u
    obtain ⟨P,hP⟩ := mfderiv_invertible_of_localDiffeomorphAt (hp (proj x))
    refine ⟨v,P.injective ?_⟩
    have h := congrArg (fun L : M.model →L[ℂ] S.model => L v)
      (cover_square_derivatives X M p q proj hp hq over x)
    change (mfderiv J(X.total) J(S) X.projection (q x)) (mfderiv J(M) J(X.total) q x v) =
      (mfderiv J(T) J(S) p (proj x)) (mfderiv J(M) J(T) proj x v) at h
    rw [hv,hu,← hP] at h
    exact h.symm
  theta := pulledTheta X M p q proj
  vertical x b := by
    obtain ⟨P,hP⟩ := mfderiv_invertible_of_localDiffeomorphAt (hp (proj x))
    apply P.injective
    have h := congrArg (fun L : M.model →L[ℂ] S.model => L (pulledTheta X M p q proj x b))
      (cover_square_derivatives X M p q proj hp hq over x)
    change (mfderiv J(X.total) J(S) X.projection (q x))
        (mfderiv J(M) J(X.total) q x (pulledTheta X M p q proj x b)) =
      (mfderiv J(T) J(S) p (proj x)) (mfderiv J(M) J(T) proj x (pulledTheta X M p q proj x b)) at h
    erw [pulledTheta_map X M p q proj hq, X.vertical, ← hP] at h
    simpa only [map_zero] using! h.symm
  holomorphic O hO v hv x hx := by
    obtain ⟨w,W,hW,hxW,hw,he⟩ := pulledField_localTest X M p q proj hp over x O hO hx v hv
    have H := (X.holomorphic W hW w hw (q x) hxW).mdifferentiableAt
      ((hW.preimage X.projection.holomorphic.continuous).mem_nhds hxW)
    have h := pullField_holomorphicAt hq x _ H
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply h.congr_of_eventuallyEq
    exact he.mono fun z hz => congrArg (fun t : M.model => (⟨z,t⟩ : TangentBundle J(M) M.carrier)) hz
  commutation O hO v w hv hw x hx := by
    let := FiniteDimensional.completeSpace ℂ M.model
    let := FiniteDimensional.completeSpace ℂ X.total.model
    obtain ⟨a,U,hU,hxU,ha,ea⟩ := pulledField_localTest X M p q proj hp over x O hO hx v hv
    obtain ⟨b,V,hV,hxV,hb,eb⟩ := pulledField_localTest X M p q proj hp over x O hO hx w hw
    have A := (X.holomorphic U hU a ha (q x) hxU).mdifferentiableAt
      ((hU.preimage X.projection.holomorphic.continuous).mem_nhds hxU)
    have B := (X.holomorphic V hV b hb (q x) hxV).mdifferentiableAt
      ((hV.preimage X.projection.holomorphic.continuous).mem_nhds hxV)
    have h := mpullback_mlieBracket A B ((hq x).contMDiffAt) le_top
    change mlieBracket J(M) (fun y => pulledTheta X M p q proj y (v (proj y)))
      (fun y => pulledTheta X M p q proj y (w (proj y))) x = 0
    rw [ea.mlieBracket_vectorField_eq eb, ← h, mpullback_apply,
      X.commutation (U ∩ V) (hU.inter hV) a b (ha.mono inter_subset_left) (hb.mono inter_subset_right)
        (q x) ⟨hxU,hxV⟩,map_zero]

end NonlinearHodge.PaperGeometry.HiggsMorphisms
