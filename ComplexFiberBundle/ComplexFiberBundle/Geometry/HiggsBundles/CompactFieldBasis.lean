import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedFieldData

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

open ComplexFiberBundle.Geometry.ChernConnections.Assoc423
open NzLean.NonlinearHarmonicMetrics.Definition55
open NzLean.NonlinearHarmonicMetrics.Definition56

namespace ComplexFiberBundle.Geometry.HiggsBundles.Assoc58

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TY" => (ModelWithCorners.tangent IY)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "FJ" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,D)
local notation "JY" => 𝓘(ℂ,Y.model)
local notation "JS" => 𝓘(ℂ,S.model)
local notation "JH" => 𝓘(ℂ,H.model)
local instance localReal58 (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier :=
  Submersion.underlyingRealManifold (E := M.model) (X := M.carrier)


section Gauges
omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

theorem Cover.overlap (U : Cover Q i) (a b s : S.carrier)
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) :
    ∃! k : J, i.bundle.act ((U.F a).σ s,k) = (U.F b).σ s :=
  i.bundle.torsor _ _ (((U.F a).section_eq s ha).trans ((U.F b).section_eq s hb).symm)

def Cover.change (U : Cover Q i) (a b s : S.carrier) : J := by
  classical
  exact if h : s ∈ U.patch a ∩ U.patch b then (U.overlap a b s h.1 h.2).choose else 1

theorem Cover.change_eq (U : Cover Q i) {a b s : S.carrier}
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) :
    i.bundle.act ((U.F a).σ s,U.change a b s) = (U.F b).σ s := by
  rw [Cover.change,dite_eq_left (show s ∈ U.patch a ∩ U.patch b from ⟨ha,hb⟩)]
  exact (U.overlap a b s ha hb).choose_spec.1

theorem Cover.change_unique (U : Cover Q i) {a b s : S.carrier}
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) {k : J}
    (h : i.bundle.act ((U.F a).σ s,k) = (U.F b).σ s) :
    U.change a b s = k :=
  (U.overlap a b s ha hb).unique (U.change_eq ha hb) h

theorem Cover.change_mul (U : Cover Q i) {a b c s : S.carrier}
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) (hc : s ∈ U.patch c) :
    U.change a b s * U.change b c s = U.change a c s := by
  symm
  apply U.change_unique ha hc
  rw [← i.bundle.rightMul,U.change_eq ha hb,U.change_eq hb hc]

theorem Cover.change_one (U : Cover Q i) {a s : S.carrier} (ha : s ∈ U.patch a) :
    U.change a a s = 1 :=
  U.change_unique ha ha (i.bundle.rightOne _)

theorem Cover.change_smooth (U : Cover Q i) (a b : S.carrier) :
    ContMDiffOn IS FJ ∞ (U.change a b) (U.patch a ∩ U.patch b) := by
  intro s hs
  obtain ⟨k,hk,he⟩ := reduced_change_germ (U.F a) (U.F b) hs
  apply ContMDiffAt.contMDiffWithinAt
  apply hk.congr_of_eventuallyEq
  filter_upwards [he,(U.F a).open_base.mem_nhds hs.1,(U.F b).open_base.mem_nhds hs.2]
    with t ht ha hb
  exact U.change_unique (a:=a) (b:=b) ha hb ht.1

theorem Cover.change_action (U : Cover Q i) {a b s : S.carrier}
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) (y : Y.carrier) :
    transition (U.F a).chart (U.F b).chart s y = C.hom (U.change a b s) • y := by
  obtain ⟨k,_,he⟩ := reduced_change_germ (U.F a) (U.F b) ⟨ha,hb⟩
  rw [U.change_unique ha hb he.self_of_nhds.1]
  exact he.self_of_nhds.2 y

end Gauges

/-- A smooth adjoint-valued (1,0)-form, expressed in an arbitrary
system of compact frames. Integrability and the Higgs equation are
unnecessary for the adaptedness and conjugation identities. -/
structure PrincipalForm (U : Cover Q i) where
  T : S.carrier → S.carrier → S.model →ₗ[ℂ] H.model
  smooth : ∀ a p u, SmoothBase S (U.patch a ∩ (chartAt S.model p).source)
    (fun s => T a s (baseVector S p s u))
  glue : ∀ (a b s : S.carrier), s ∈ U.patch a → s ∈ U.patch b → ∀ v : S.model,
    T a s v = adG C (U.change a b s) (T b s v)

open Complex

def inclusion (C : CompactLieInclusion H.model K H.carrier J) : K →L[ℝ] H.model :=
  tangentD ℝ K H.model (fun u => C.hom u) 1

def compactSplit (C : CompactLieInclusion H.model K H.carrier J) :
    (K × K) ≃ₗ[ℝ] H.model :=
  LinearEquiv.ofBijective
    (show (K × K) →ₗ[ℝ] H.model from {
      toFun := fun x => inclusion C x.1 + I • inclusion C x.2
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
        abel
      map_smul' := by
        intro r a
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add]
        rw [smul_comm I r] }) C.realForm

section RealForm
omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]

theorem split_apply (C : CompactLieInclusion H.model K H.carrier J) (x y : K) :
    compactSplit C (x,y) = inclusion C x + I • inclusion C y := rfl

theorem split_i (C : CompactLieInclusion H.model K H.carrier J) (x y : K) :
    I • compactSplit C (x,y) = compactSplit C (-y,x) := by
  rw [split_apply,smul_add,smul_smul,I_mul_I,neg_one_smul,split_apply,map_neg,add_comm]

theorem split_c (C : CompactLieInclusion H.model K H.carrier J) (z : ℂ) (x y : K) :
    z • compactSplit C (x,y) =
      compactSplit C (z.re • x - z.im • y, z.re • y + z.im • x) := by
  have h (v : H.model) (r : ℝ) : (r : ℂ) • v = r • v := by
    rw [show (r : ℂ) = r • (1:ℂ) by simp,smul_assoc,one_smul]
  calc
    _ = (z.re + z.im * I : ℂ) • compactSplit C (x,y) := by rw [re_add_im]
    _ = _ := by
      rw [add_smul,mul_smul,h,h,split_i,← map_smul,← map_smul,← map_add]
      apply congrArg (compactSplit C)
      exact Prod.ext (by simp [sub_eq_add_neg]) rfl

/-- Minus the involution of the principal Lie algebra relative to
its compact real form. -/
def negativeBar (C : CompactLieInclusion H.model K H.carrier J) :
    H.model →ₛₗ[starRingEnd ℂ] H.model where
  toFun z := compactSplit C (-((compactSplit C).symm z).1,((compactSplit C).symm z).2)
  map_add' a b := by
    rw [map_add (compactSplit C).symm,← map_add (compactSplit C)]
    apply congrArg (compactSplit C)
    exact Prod.ext (by simp [add_comm]) rfl
  map_smul' c a := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (compactSplit C).surjective a
    rw [split_c,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,split_c]
    apply congrArg (compactSplit C)
    simp only [conj_re,conj_im,smul_neg,neg_smul,neg_neg]
    exact Prod.ext (by abel) rfl

theorem negativeBar_apply (C : CompactLieInclusion H.model K H.carrier J) (x y : K) :
    negativeBar C (compactSplit C (x,y)) = compactSplit C (-x,y) := by
  change compactSplit C (-((compactSplit C).symm _).1,((compactSplit C).symm _).2) = _
  rw [LinearEquiv.symm_apply_apply]

theorem tauG_apply (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) (x y : K) :
    tauG H Y (compactSplit C (x,y)) = tauK C Y x + I • tauK C Y y := by
  rw [split_apply,map_add,map_smul,tauK_via_complex Q C x,tauK_via_complex Q C y]
  rfl

end RealForm

section Basis
variable (C : CompactLieInclusion H.model K H.carrier J) (Y : ComplexManifold.{0})
    [MulAction H.carrier Y.carrier]
omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]

abbrev FieldIndex := Fin (Module.finrank ℝ (LinearMap.range (tauK C Y)))

def fieldBasis : Module.Basis (FieldIndex C Y) ℝ (LinearMap.range (tauK C Y)) :=
  Module.finBasis ℝ (LinearMap.range (tauK C Y))

def generator (j : FieldIndex C Y) : K :=
  (fieldBasis C Y j).property.choose

theorem generator_spec (j : FieldIndex C Y) :
    tauK C Y (generator C Y j) = (fieldBasis C Y j).val :=
  (fieldBasis C Y j).property.choose_spec

def realCoord (j : FieldIndex C Y) : K →ₗ[ℝ] ℝ :=
  ((fieldBasis C Y).coord j).comp (tauK C Y).rangeRestrict

def complexCoord (j : FieldIndex C Y) : H.model →ₗ[ℂ] ℂ where
  toFun z := ⟨realCoord C Y j ((compactSplit C).symm z).1,
    realCoord C Y j ((compactSplit C).symm z).2⟩
  map_add' a b := by
    rw [map_add]
    exact Complex.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' z a := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (compactSplit C).surjective a
    rw [split_c,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    apply Complex.ext
    · simp [smul_eq_mul]
    · simp [smul_eq_mul]

theorem basis_sum (a : K) :
    tauK C Y a = ∑ j : FieldIndex C Y, realCoord C Y j a • (fieldBasis C Y j).val := by
  have h := congrArg (LinearMap.range (tauK C Y)).subtype
    ((fieldBasis C Y).sum_repr ((tauK C Y).rangeRestrict a))
  simpa only [map_sum,map_smul] using! h.symm

theorem basis_sum_complex (a : K) :
    tauK C Y a = ∑ j : FieldIndex C Y, (realCoord C Y j a : ℂ) • (fieldBasis C Y j).val := by
  rw [basis_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (realCoord C Y j a : ℂ) = realCoord C Y j a • (1:ℂ) by simp,smul_assoc,one_smul]

theorem basis_realFrame :
    RealFrame Y (n := Module.finrank ℝ (LinearMap.range (tauK C Y)))
      (LinearMap.range (tauK C Y) : Set (Y.carrier → Y.model))
      (fun j => (fieldBasis C Y j).val) := by
  let B := fieldBasis C Y
  let e := B.equivFun.symm
  have he (c : FieldIndex C Y → ℝ) :
      realSum Y (fun j => (B j).val) c = (e c).val := by
    have h : (e c).val = ∑ j, c j • (B j).val := by
      have h1 := congrArg (LinearMap.range (tauK C Y)).subtype (B.equivFun_symm_apply c)
      simpa only [map_sum,map_smul] using! h1
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    change (c j : ℂ) • (B j).val = c j • (B j).val
    rw [show (c j : ℂ) = c j • (1:ℂ) by simp,smul_assoc,one_smul]
  constructor
  · intro a b hab
    apply e.injective
    apply Subtype.ext
    exact (he a).symm.trans (hab.trans (he b))
  · ext V
    constructor
    · rintro ⟨a,rfl⟩
      rw [he]
      exact (e a).property
    · intro hv
      obtain ⟨a,ha⟩ := e.surjective ⟨V,hv⟩
      exact ⟨a,(he a).trans (congrArg Subtype.val ha)⟩

end Basis

section Expansions
omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

theorem tauG_expand (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) (a : H.model) :
    tauG H Y a = ∑ j : FieldIndex C Y, complexCoord C Y j a • (fieldBasis C Y j).val := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (compactSplit C).surjective a
  rw [tauG_apply Q C x y,basis_sum_complex C Y x,basis_sum_complex C Y y,
    Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul,← add_smul]
  apply congrArg (fun z : ℂ => z • (fieldBasis C Y j).val)
  change (realCoord C Y j x : ℂ) + I * (realCoord C Y j y : ℂ) =
      (⟨realCoord C Y j ((compactSplit C).symm (compactSplit C (x,y))).1,
        realCoord C Y j ((compactSplit C).symm (compactSplit C (x,y))).2⟩ : ℂ)
  rw [LinearEquiv.symm_apply_apply]
  apply Complex.ext <;> simp

variable {U : Cover Q i}

def PrincipalForm.coefficient (θ : PrincipalForm U) (a : S.carrier)
    (j : FieldIndex C Y) : ScalarForm S :=
  fun s => (complexCoord C Y j).comp (θ.T a s)

theorem PrincipalForm.coefficient_smooth (θ : PrincipalForm U) (a : S.carrier)
    (j : FieldIndex C Y) (p : S.carrier) (u : S.model) :
    SmoothBase S (U.patch a ∩ (chartAt S.model p).source)
      (fun s => θ.coefficient a j s (baseVector S p s u)) := by
  let c := LinearMap.toContinuousLinearMap ((complexCoord C Y j).restrictScalars ℝ)
  have hc : ContMDiff 𝓘(ℝ,H.model) 𝓘(ℝ,ℂ) ∞ c := c.contDiff.contMDiff
  exact hc.comp_contMDiffOn (θ.smooth a p u)

def PrincipalForm.induced (θ : PrincipalForm U) (s : S.carrier) :
    S.model →ₗ[ℂ] (Y.carrier → Y.model) :=
  (tauG H Y).comp (θ.T s s)

def PrincipalForm.bar (θ : PrincipalForm U) (a s : S.carrier) :
    S.model →ₛₗ[starRingEnd ℂ] H.model :=
  (negativeBar C).comp (θ.T a s)

omit [FiniteDimensional ℝ K] in
theorem PrincipalForm.bar_smooth (θ : PrincipalForm U) (a p : S.carrier) (u : S.model) :
    SmoothBase S (U.patch a ∩ (chartAt S.model p).source)
      (fun s => θ.bar a s (baseVector S p s u)) := by
  let r : H.model →ₗ[ℝ] H.model := {
    toFun := negativeBar C
    map_add' := map_add _
    map_smul' := by
      intro c v
      have h (a : H.model) : (c : ℂ) • a = c • a := by
        rw [show (c : ℂ) = c • (1:ℂ) by simp,smul_assoc,one_smul]
      rw [← h,map_smulₛₗ]
      simp only [conj_ofReal,h,RingHom.id_apply] }
  have hc : ContMDiff 𝓘(ℝ,H.model) 𝓘(ℝ,H.model) ∞ (LinearMap.toContinuousLinearMap r) :=
    (LinearMap.toContinuousLinearMap r).contDiff.contMDiff
  exact hc.comp_contMDiffOn (θ.smooth a p u)
end Expansions

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
