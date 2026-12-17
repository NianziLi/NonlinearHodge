import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedAdjointForm
import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedUnitaryModel
import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedVerticalFields
import ComplexFiberBundle.Geometry.HiggsBundles.InfinitesimalAssociatedIsometries
import ComplexFiberBundle.Geometry.HiggsBundles.AdjointAssociatedFields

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
local instance assoc58Real (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier :=
  Submersion.underlyingRealManifold (E := M.model) (X := M.carrier)


open Complex
open private inversePush
  from ComplexFiberBundle.Geometry.KahlerFibrations.CompatibleUnitaryAtlases

variable {U : Cover Q i}

section Coordinate
omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

def Cover.push (U : Cover Q i) (a s : S.carrier) :=
  manifoldFiberPushforward (V := Y.model) (U.e a s)

def Cover.field (U : Cover Q i) (a : S.carrier) (j : FieldIndex C Y) (s : S.carrier) :=
  tauK C Y (adK C (U.change s a s) (generator C Y j))

omit [FiniteDimensional ℝ K] in
theorem Cover.e_center (U : Cover Q i) (s : S.carrier) : U.e s s = Equiv.refl _ := by
  apply Equiv.ext
  intro y
  change transition (U.F s).chart (U.F s).chart s y = y
  rw [U.change_action (U.covers s) (U.covers s),U.change_one (U.covers s),map_one,one_smul]

omit [FiniteDimensional ℝ K] in
theorem Cover.push_injective (U : Cover Q i) {a s : S.carrier} (ha : s ∈ U.patch a) :
    Function.Injective (U.push a s) :=
  (show Function.LeftInverse (manifoldFiberPushforward (V := Y.model) (U.e a s).symm)
    (U.push a s) from inversePush _ (U.e_hol a s ha) (U.e_holInv a s ha)).injective

theorem Cover.push_field (U : Cover Q i) {a b s : S.carrier}
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) (j : FieldIndex C Y) :
    U.push b s (U.field a j s) =
      tauK C Y (adK C (U.change b a s) (generator C Y j)) := by
  rw [Cover.push,Cover.field,push_adK Q C _ (U.e b s) (U.change_action hb (U.covers s)),
    ← adK_mul,U.change_mul hb (U.covers s) ha]

theorem Cover.push_frame (U : Cover Q i) {a s : S.carrier}
    (ha : s ∈ U.patch a) (j : FieldIndex C Y) :
    U.push a s (U.field a j s) = (fieldBasis C Y j).val := by
  rw [U.push_field ha ha,U.change_one ha,adK_one,generator_spec]

theorem Cover.push_realSum (U : Cover Q i) {a s : S.carrier}
    (ha : s ∈ U.patch a) (c : FieldIndex C Y → ℝ) :
    U.push a s (realSum Y (fun j => U.field a j s) c) =
      realSum Y (fun j => (fieldBasis C Y j).val) c := by
  change U.push a s (∑ j, (c j : ℂ) • U.field a j s) =
    ∑ j, (c j : ℂ) • (fieldBasis C Y j).val
  simp only [map_sum,map_smul,U.push_frame ha]

theorem Cover.frame (U : Cover Q i) {a s : S.carrier} (ha : s ∈ U.patch a) :
    RealFrame Y (n := Module.finrank ℝ (LinearMap.range (tauK C Y)))
      (LinearMap.range (tauK C Y) : Set (Y.carrier → Y.model))
      (fun j => U.field a j s) := by
  have h := basis_realFrame C Y
  constructor
  · intro c d hc
    apply h.1
    exact (U.push_realSum ha c).symm.trans
      ((congrArg (U.push a s) hc).trans (U.push_realSum ha d))
  · ext v
    constructor
    · rintro ⟨c,rfl⟩
      let L := LinearMap.range (tauK C Y)
      have he : (realSum Y (fun j => U.field a j s) c : Y.carrier → Y.model) ∈ L := by
        change (∑ j, (c j : ℂ) • U.field a j s) ∈ L
        apply Submodule.sum_mem
        intro j _
        rw [show (c j : ℂ) = c j • (1:ℂ) by simp,smul_assoc,one_smul]
        exact L.smul_mem _ ⟨_,rfl⟩
      exact he
    · intro hv
      have hV : U.push a s v ∈ LinearMap.range (tauK C Y) := by
        rcases hv with ⟨k,rfl⟩
        unfold Cover.push
        rw [push_adK Q C _ (U.e a s) (U.change_action ha (U.covers s))]
        exact ⟨_,rfl⟩
      obtain ⟨c,hc⟩ := (show U.push a s v ∈
          Set.range (realSum Y (fun j => (fieldBasis C Y j).val)) from
        by rw [h.2]; exact hV)
      exact ⟨c,U.push_injective ha ((U.push_realSum ha c).trans hc)⟩

end Coordinate

section SmoothFrame
omit [T2Space J] [SecondCountableTopology J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

def Cover.column (U : Cover Q i) (a b : S.carrier) (j l : FieldIndex C Y)
    (s : S.carrier) : ℝ :=
  realCoord C Y l (adK C (U.change b a s) (generator C Y j))

theorem Cover.column_smooth (U : Cover Q i) (a b : S.carrier) (j l : FieldIndex C Y) :
    SmoothBase S (U.patch a ∩ U.patch b) (U.column a b j l) := by
  have hc : ContMDiff FJ 𝓘(ℝ,ℝ) ∞ (realCoord C Y l) :=
    (LinearMap.toContinuousLinearMap (realCoord C Y l)).contDiff.contMDiff
  rw [Set.inter_comm]
  exact (hc.comp (smooth_adK C (generator C Y j))).comp_contMDiffOn (U.change_smooth b a)

omit [IsManifold 𝓘(ℝ,K) ∞ J] in
theorem Cover.in_frame (U : Cover Q i) {a b s : S.carrier}
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) (j : FieldIndex C Y) :
    U.field a j s = realSum Y (fun l => U.field b l s) (fun l => U.column a b j l s) := by
  apply U.push_injective hb
  rw [U.push_realSum hb,U.push_field ha hb]
  exact basis_sum_complex C Y _

theorem Cover.field_smooth (U : Cover Q i) (hne : S.carrier → Nonempty Y.carrier)
    (hB : ∀ j, NzLean.NonlinearHarmonicMetrics.Definition55.HolomorphicField Y
      (fieldBasis C Y j).val) (a : S.carrier) (j : FieldIndex C Y) :
    SmoothVertical (U.model.family hne) (U.patch a) (fun s _ => U.field a j s) := by
  apply smoothVertical_of_pushforward
  intro b
  refine ⟨fun s => ∑ l, (U.column a b j l s : ℂ) • (fieldBasis C Y l).val,
    ?_,smoothRealFieldSum (S := S) (Y := Y) (U.patch a ∩ U.patch b)
    (fun l => (fieldBasis C Y l).val) hB (U.column a b j) (U.column_smooth a b j)⟩
  intro s ha hb
  exact (U.push_field ha hb j).trans (basis_sum_complex C Y _)

/-- This is the real associated bundle P_K ×_K k_Y. In the frame of a
base chart its generators are constant. In another frame the columns
are the coordinates of the actual adjoint pushforward. -/
def Cover.bundle (U : Cover Q i) (hne : S.carrier → Nonempty Y.carrier)
    (hB : ∀ j, NzLean.NonlinearHarmonicMetrics.Definition55.HolomorphicField Y
      (fieldBasis C Y j).val) : RealFieldBundle (U.model.family hne) where
  space _ := (LinearMap.range (tauK C Y) : Set (Y.carrier → Y.model))
  patch := U.patch
  patchOpen := fun a => (U.F a).open_base
  covers := U.covers
  rank _ := Module.finrank ℝ (LinearMap.range (tauK C Y))
  frame a j s _ := U.field a j s
  basis _ _ h := U.frame h
  smooth := U.field_smooth hne hB
  transitions a b j := ⟨_,U.column_smooth a b j,fun _ ha hb => U.in_frame ha hb j⟩
end SmoothFrame

section Higgs
omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

def Cover.metric (U : Cover Q i) (hne : S.carrier → Nonempty Y.carrier)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w) (hi : Isometric C w) :
    FiberwiseKahlerMetric (U.model.family hne) := by
  refine U.model.metric hne w hw ?_
  intro a s ha y u v
  have h : (fun z => U.model.e a s z) =
      (fun z : Y.carrier => C.hom (U.change a s s) • z) :=
    funext (U.change_action (a:=a) (s:=s) ha (U.covers s))
  change w.eval (U.e a s y,tangentD ℂ Y.model Y.model (U.e a s) y u,
    tangentD ℂ Y.model Y.model (U.e a s) y v) = _
  change (U.e a s : Y.carrier → Y.carrier) = _ at h
  rw [h]
  exact hi _ y u v

abbrev Cover.basisHol (_U : Cover Q i) (w : SuspendedMetric.Tensor Y)
    (hw : SuspendedMetric.Kahler Y w) (hi : Isometric C w) (j : FieldIndex C Y) :
    NzLean.NonlinearHarmonicMetrics.Definition55.HolomorphicField Y (fieldBasis C Y j).val :=
  (tauK_aut Q C w hw hi (fieldBasis C Y j)).1

omit [FiniteDimensional ℝ K] in
theorem adG_split (C : CompactLieInclusion H.model K H.carrier J) (k : J) (x y : K) :
    adG C k (compactSplit C (x,y)) = compactSplit C (adK C k x,adK C k y) := by
  rw [split_apply,map_add,map_smul,split_apply]
  unfold inclusion
  rw [adG_intertwines,adG_intertwines]

omit [FiniteDimensional ℝ K] in
theorem negativeBar_comm (C : CompactLieInclusion H.model K H.carrier J) (k : J)
    (v : H.model) : negativeBar C (adG C k v) = adG C k (negativeBar C v) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (compactSplit C).surjective v
  rw [adG_split,negativeBar_apply,negativeBar_apply,adG_split,map_neg]

omit [FiniteDimensional ℝ K] in
theorem PrincipalForm.bar_glue (θ : PrincipalForm U) {a b s : S.carrier}
    (ha : s ∈ U.patch a) (hb : s ∈ U.patch b) (v : S.model) :
    θ.bar a s v = adG C (U.change a b s) (θ.bar b s v) := by
  change negativeBar C (θ.T a s v) = adG C _ (negativeBar C (θ.T b s v))
  rw [θ.glue a b s ha hb,negativeBar_comm]

omit [FiniteDimensional ℝ K] in
theorem PrincipalForm.push_induced (θ : PrincipalForm U) (a s : S.carrier)
    (ha : s ∈ U.patch a) (v : S.model) :
    U.push a s (θ.induced s v) = tauG H Y (θ.T a s v) := by
  change manifoldFiberPushforward (U.e a s) (tauG H Y (θ.T s s v)) = _
  rw [push_adG Q C _ (U.e a s) (U.change_action ha (U.covers s)),θ.glue a s s ha (U.covers s)]

omit [FiniteDimensional ℝ K] in
theorem PrincipalForm.push_bar (θ : PrincipalForm U) (a s : S.carrier)
    (ha : s ∈ U.patch a) (v : S.model) :
    U.push a s (tauG H Y (θ.bar s s v)) = tauG H Y (θ.bar a s v) := by
  rw [Cover.push,push_adG Q C _ (U.e a s) (U.change_action ha (U.covers s)),
    θ.bar_glue ha (U.covers s)]

def PrincipalForm.associated (θ : PrincipalForm U) (hne : S.carrier → Nonempty Y.carrier)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w) (hi : Isometric C w) :
    RelativeHiggs (U.model.family hne) :=
  U.model.higgs hne θ.induced (fun j => (fieldBasis C Y j).val) (U.basisHol w hw hi)
    θ.coefficient θ.coefficient_smooth
    (fun a s ha v => (θ.push_induced a s ha v).trans (tauG_expand Q C _)) U.e_center

theorem PrincipalForm.expansion (θ : PrincipalForm U) (a s : S.carrier)
    (ha : s ∈ U.patch a) (v : S.model) :
    θ.induced s v = ∑ j, θ.coefficient a j s v • U.field a j s := by
  apply U.push_injective ha
  simp only [θ.push_induced a s ha v,map_sum,map_smul,U.push_frame ha]
  exact tauG_expand Q C _

end Higgs

section Adapted
omit [T2Space J] [SecondCountableTopology J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

def Cover.realBundle (U : Cover Q i) (hne : S.carrier → Nonempty Y.carrier)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w) (hi : Isometric C w) :
    RealFieldBundle (U.model.family hne) :=
  U.bundle hne (U.basisHol w hw hi)

variable (θ : PrincipalForm U) (hne : S.carrier → Nonempty Y.carrier)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (hi : Isometric C w) (hd : Direct C Y)

include hd in
theorem PrincipalForm.adaptedWith :
    AdaptedWith (θ.associated hne w hw hi) (U.metric hne w hw hi) (U.realBundle hne w hw hi) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s V hV
    exact tauK_aut Q C w hw hi ⟨V,hV⟩
  · intro s
    change TotallyReal Y (LinearMap.range (tauK C Y) : Set (Y.carrier → Y.model))
    apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · exact ⟨Submodule.zero_mem _,0,Submodule.zero_mem _,smul_zero _⟩
    · rintro V ⟨hV,L,hL,h⟩
      change I • (L : Y.carrier → Y.model) = V at h
      have hzero := hd ⟨L,hL⟩ (h.symm ▸ hV)
      have hl : (L : Y.carrier → Y.model) = 0 := congrArg Subtype.val hzero
      rw [← h,hl,smul_zero]
  · intro s v
    change tauG H Y (θ.T s s v) ∈ complexification Y
      (LinearMap.range (tauK C Y) : Set (Y.carrier → Y.model))
    obtain ⟨⟨x,y⟩,h⟩ := (compactSplit C).surjective (θ.T s s v)
    exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,(congrArg (tauG H Y) h.symm).trans (tauG_apply Q C x y)⟩
  · intro a
    exact ⟨θ.coefficient a,θ.coefficient_smooth a,fun s ha v => θ.expansion a s ha v⟩

theorem PrincipalForm.barAt (s : S.carrier) (v : S.model) :
    (conjugateHiggsForm (θ.associated hne w hw hi) (U.metric hne w hw hi)
      (U.realBundle hne w hw hi) (θ.adaptedWith hne w hw hi hd)).value s v =
        tauG H Y (θ.bar s s v) := by
  obtain ⟨⟨x,y⟩,h⟩ := (compactSplit C).surjective (θ.T s s v)
  have e : tauG H Y (θ.T s s v) = tauK C Y x + I • tauK C Y y :=
    (congrArg (tauG H Y) h.symm).trans (tauG_apply Q C x y)
  have h₁ := conjugateHiggsForm_split (θ.associated hne w hw hi) (U.metric hne w hw hi)
    (U.realBundle hne w hw hi) (θ.adaptedWith hne w hw hi hd) s v
    (a := tauK C Y x) (b := tauK C Y y) ⟨x,rfl⟩ ⟨y,rfl⟩ e
  refine h₁.trans ?_
  change -(tauK C Y x) + I • tauK C Y y = tauG H Y (negativeBar C (θ.T s s v))
  rw [← h,negativeBar_apply,tauG_apply Q,map_neg]

theorem PrincipalForm.barInEveryFrame (a s : S.carrier) (ha : s ∈ U.patch a) (v : S.model) :
    U.push a s ((conjugateHiggsForm (θ.associated hne w hw hi) (U.metric hne w hw hi)
      (U.realBundle hne w hw hi) (θ.adaptedWith hne w hw hi hd)).value s v) =
        tauG H Y (θ.bar a s v) := by
  exact (congrArg (U.push a s) (θ.barAt hne w hw hi hd s v)).trans (θ.push_bar a s ha v)
end Adapted

section Bar
omit [T2Space J] [SecondCountableTopology J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

variable (θ : PrincipalForm U) (hne : S.carrier → Nonempty Y.carrier)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (hi : Isometric C w) (hd : Direct C Y)

def PrincipalForm.barCoeff (θ : PrincipalForm U) (a : S.carrier) (j : FieldIndex C Y) : AntiScalarForm S :=
  fun s => (complexCoord C Y j).comp (θ.bar a s)

omit [IsManifold 𝓘(ℝ,K) ∞ J] in
theorem PrincipalForm.barCoeff_smooth (a : S.carrier) (j : FieldIndex C Y)
    (p : S.carrier) (u : S.model) :
    SmoothBase S (U.patch a ∩ (chartAt S.model p).source)
      (fun s => θ.barCoeff a j s (baseVector S p s u)) := by
  let c := LinearMap.toContinuousLinearMap ((complexCoord C Y j).restrictScalars ℝ)
  have hc : ContMDiff 𝓘(ℝ,H.model) 𝓘(ℝ,ℂ) ∞ c := c.contDiff.contMDiff
  exact hc.comp_contMDiffOn (θ.bar_smooth a p u)

omit [IsManifold 𝓘(ℝ,K) ∞ J] in
theorem PrincipalForm.barExpansion (a s : S.carrier) (ha : s ∈ U.patch a) (v : S.model) :
    tauG H Y (θ.bar s s v) = ∑ j, θ.barCoeff a j s v • U.field a j s := by
  apply U.push_injective ha
  simp only [θ.push_bar a s ha v,map_sum,map_smul,U.push_frame ha]
  exact tauG_expand Q C _

/-- Apply the actual infinitesimal action to the principal conjugate,
independently of the adaptedness and reality hypotheses. -/
def PrincipalForm.inducedBar (θ : PrincipalForm U) (hne : S.carrier → Nonempty Y.carrier)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w) (hi : Isometric C w) : Form01 (U.realBundle hne w hw hi) where
  value s := (tauG H Y).comp (θ.bar s s)
  mem s v := by
    obtain ⟨⟨x,y⟩,h⟩ := (compactSplit C).surjective (θ.bar s s v)
    exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,(congrArg (tauG H Y) h.symm).trans (tauG_apply Q C x y)⟩
  smooth a := ⟨θ.barCoeff a,θ.barCoeff_smooth a,fun s ha v => θ.barExpansion a s ha v⟩

private theorem form_ext {S' : ComplexManifold.{0}} {f : ComplexFamily S'}
    {B : RealFieldBundle f} (w z : Form01 B)
    (h : ∀ s v, w.value s v = z.value s v) : w = z := by
  rcases w with ⟨w,hw,sw⟩
  rcases z with ⟨z,hz,sz⟩
  have eq : w = z := funext fun s => LinearMap.ext (h s)
  subst z
  rfl

theorem PrincipalForm.conjugate_eq :
    conjugateHiggsForm (θ.associated hne w hw hi) (U.metric hne w hw hi)
      (U.realBundle hne w hw hi) (θ.adaptedWith hne w hw hi hd) =
    θ.inducedBar hne w hw hi :=
  form_ext _ _ (θ.barAt hne w hw hi hd)

end Bar

section Result
open NzLean.NonlinearHarmonicMetrics.Lemma54 (PrincipalDolbeault inducedOperator fiberCoordinate gaugeFrameAt)
omit [T2Space J] [SecondCountableTopology J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]

omit [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ,K) ∞ J] in
/-- Family nonemptiness in Definition 5.5 amounts to surjectivity of
the associated projection. The empty base is allowed. -/
theorem Cover.fibers_iff (U : Cover Q i) :
    (S.carrier → Nonempty Y.carrier) ↔ Function.Surjective Q.f := by
  constructor
  · intro h s
    obtain ⟨y⟩ := h s
    exact ⟨(U.centeredEquiv s y).val,(U.centeredEquiv s y).property⟩
  · intro h s
    obtain ⟨x,hx⟩ := h s
    exact ⟨(U.centeredEquiv s).symm ⟨x,hx⟩⟩

/-- Li–Sheng, Lemma 5.8. The hypotheses of integrability and
holomorphicity of the principal form can be omitted. We use the actual
smooth adjoint field of Lemma 5.4 in any system of reduction charts,
which exists by `Cover.canonical`. The field, its conjugate, the bundle
of infinitesimal isometries and the fibrewise metric are all constructed
here. The stronger aut-finiteness condition of Definition 5.5 is neither
required nor claimed. -/
theorem associatedConjugateHiggsField
    (U : Cover Q i) (hne : S.carrier → Nonempty Y.carrier)
    (θP : NzLean.NonlinearHarmonicMetrics.Lemma54.AdjointHiggsField
      U.principal U.principalCover)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (hi : Isometric C w) (hd : Direct C Y) :
    let θ := U.adjointForm θP
    let f := U.model.family hne
    let m := U.metric hne w hw hi
    let B := U.realBundle hne w hw hi
    let Θ := θ.associated hne w hw hi
    (∀ s : S.carrier, m.form s = w ∧
      B.space s = (LinearMap.range (tauK C Y) : Set (Y.carrier → Y.model))) ∧
    (∀ (a s : S.carrier), ∀ h : s ∈ U.patch a, ∀ y : Y.carrier,
      Q.q (i.inc ((U.F a).σ s),f.trivialize a s h y) =
        (U.centeredEquiv s y).val) ∧
    (∀ (a s : S.carrier), s ∈ U.patch a → ∀ v : S.model,
      U.push a s (Θ.value s v) = tauG H Y (θP.T a s v)) ∧
    Function.Bijective U.toAssociated ∧
    (∀ (A : PrincipalDolbeault U.principal U.principalCover)
        (a s : S.carrier) (hs : s ∈ U.patch a)
        (x : NzLean.ComplexGeometry.AssociatedBundle.Fiber U.principal Y s) (v : S.model),
      (inducedOperator U.principal Y U.principalCover A θP a s hs x).2 v 0 0 =
        U.push a s (Θ.value s v)
          (fiberCoordinate U.principal Y U.principalCover s x
            (gaugeFrameAt U.principal U.principalCover a s hs))) ∧
    (metricPredicates f m).thetaAdapted Θ ∧
    ∃ h : AdaptedWith Θ m B,
      conjugateHiggsForm Θ m B h = θ.inducedBar hne w hw hi ∧
      (∀ (a b s : S.carrier), s ∈ U.patch a → s ∈ U.patch b → ∀ v : S.model,
        θ.bar a s v = adG C (U.change a b s) (θ.bar b s v)) ∧
      (∀ (a p : S.carrier) (u : S.model),
        SmoothBase S (U.patch a ∩ (chartAt S.model p).source)
          (fun s => θ.bar a s (baseVector S p s u))) ∧
      ∀ (a s : S.carrier), s ∈ U.patch a → ∀ v : S.model,
        U.push a s ((conjugateHiggsForm Θ m B h).value s v) =
          tauG H Y (negativeBar C (θP.T a s v)) := by
  intro θ f m B Θ
  have h : AdaptedWith Θ m B := θ.adaptedWith hne w hw hi hd
  refine ⟨fun _ => ⟨rfl,rfl⟩,U.trivialize_quotient hne,θ.push_induced,
    U.toAssociated_bijective,?_,⟨B,h⟩,h,θ.conjugate_eq hne w hw hi hd,?_,θ.bar_smooth,θ.barInEveryFrame hne w hw hi hd⟩
  · intro A a s hs x v
    exact (U.inducedOperator_eq A θP a s hs x v).trans
      (congrFun (θ.push_induced a s hs v).symm _)
  · exact fun _ _ _ ha hb v => θ.bar_glue ha hb v
end Result

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
