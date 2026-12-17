import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiComparison
import ComplexFiberBundle.Geometry.ComplexBundles.FiberTangentGeometry
import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldTransition
import ComplexFiberBundle.Geometry.AtiyahClass.SubmersionAtiyahClass

/-! # The actual fiber derivative in the relative comparison -/

noncomputable section

open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Diffeomorphism

variable {T V Z W : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Z] [ChartedSpace T Z] [TopologicalSpace W] [ChartedSpace V W]

/-- The chain rule applied to a diffeomorphism and its inverse gives an
inverse to the actual tangent map. -/
theorem bijective_mfderiv_of_diffeomorph
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (e : Diffeomorph 𝓘(ℝ,T) 𝓘(ℝ,V) Z W n) (z : Z) :
    Function.Bijective (mfderiv 𝓘(ℝ,T) 𝓘(ℝ,V) e z) := by
  let A := mfderiv 𝓘(ℝ,T) 𝓘(ℝ,V) e z
  let B := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,T) e.symm (e z)
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  have d := (e.mdifferentiable hn0) z
  have dInv := (e.symm.mdifferentiable hn0) (e z)
  have left : (e.symm ∘ e : Z → Z) = id := funext e.symm_apply_apply
  have right : (e ∘ e.symm : W → W) = id := funext e.apply_symm_apply
  have leftD := mfderiv_comp z dInv d
  rw [left,mfderiv_id] at leftD
  have rightD := mfderiv_comp (e z) (show MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,V) e (e.symm (e z)) by
    rwa [e.symm_apply_apply]) dInv
  rw [right,mfderiv_id,e.symm_apply_apply] at rightD
  have linv : Function.LeftInverse B A := fun v => DFunLike.congr_fun leftD.symm v
  have rinv : Function.RightInverse B A := fun v => DFunLike.congr_fun rightD.symm v
  exact ⟨linv.injective,rinv.surjective⟩

end Diffeomorphism

section Fibers

open AdaptedFrames.Atlas

universe u
variable {E B U X S α : Type u} {V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace W] [ChartedSpace V W]
  {f : X → S} {cover : CoverDolbeault.OpenCover X α}
  (k : AdaptedFrames.Atlas (E := E) (B := B) f cover U)

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IU" => 𝓘(ℝ,U)
local notation "IF" => 𝓘(ℝ,V)
local notation "IP" => ModelWithCorners.prod IB IF

/-- Restrict the comparison homeomorphism over the base to an actual
fiber of the Dolbeault projection. -/
def slicedFiberComparison (F : X ≃ₜ S × W) (over : ∀ x, (F x).1 = f x) (s : S) :
    Fiber f s ≃ W where
  toFun y := (F y.val).2
  invFun w := ⟨F.symm (s,w),by rw [← over,F.apply_symm_apply]⟩
  left_inv y := by
    apply Subtype.ext
    change F.symm (s,(F y.val).2) = y.val
    have same : (s,(F y.val).2) = F y.val :=
      Prod.ext (y.property.symm.trans (over y.val).symm) rfl
    exact (congrArg F.symm same).trans (F.symm_apply_apply y.val)
  right_inv w := congrArg Prod.snd (F.apply_symm_apply (s,w))

/-- The fiberwise nonabelian Hodge comparison is a real-analytic
diffeomorphism for the actual sliced manifold structures. -/
def SlicedFiberComparisonIsAnalytic (F : X ≃ₜ S × W) (over : ∀ x, (F x).1 = f x) : Prop :=
  ∀ s : S, letI := k.fiberChartedSpace s
    ContMDiff IU IF ω (slicedFiberComparison F over s) ∧
    ContMDiff IF IU ω (slicedFiberComparison F over s).symm

include k in
omit [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U] in
/-- Base surjectivity of a holomorphic submersion persists on the
underlying real tangent spaces. -/
theorem realProjection_surjective_of_adaptedAtlas (x : X) :
    Function.Surjective (mfderiv IX IB f x) := by
  rw [(ChernConnection.mfderiv_real_of_holomorphic (k.holomorphic x)).mfderiv]
  obtain ⟨i,hi⟩ := cover.covers x
  intro v
  exact ⟨(k.standardSplitting i ⟨x,hi⟩).val v,(k.standardSplitting i ⟨x,hi⟩).property v⟩

set_option maxHeartbeats 2400000 in
/-- The differential of the comparison along the vertical kernel is
the differential on the actual fiber, via the inclusion of that fiber. -/
theorem verticalDerivative_bijective_of_slicedFiberComparison
    (hinv : k.InverseHolomorphic) (F : X ≃ₜ S × W) (over : ∀ x, (F x).1 = f x)
    (analytic : ContMDiff IX IP ω F) (fiber : SlicedFiberComparisonIsAnalytic (V := V) k F over)
    (x : X) :
    Function.Bijective (fun v : LinearMap.ker (mfderiv IX IB f x).toLinearMap =>
      (mfderiv IX IP F x v.val).2) := by
  let s := f x
  letI := k.fiberChartedSpace s
  let y : Fiber f s := ⟨x,rfl⟩
  let incl := fun z : Fiber f s => z.val
  let p := mfderiv IX IB f x
  let D := mfderiv IX IP F x
  let J := k.fiberTangentEquiv s hinv y
  have realK (v : E) : v ∈ LinearMap.ker p.toLinearMap ↔
      v ∈ TangentSequence.Vertical (E := E) (B := B) f x := by
    change mfderiv IX IB f x v = 0 ↔ mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x v = 0
    rw [(ChernConnection.mfderiv_real_of_holomorphic (k.holomorphic x)).mfderiv]
    rfl
  let j (w : U) : LinearMap.ker p.toLinearMap :=
    ⟨(J w).val,(realK (J w).val).mpr (J w).property⟩
  have bijJ : Function.Bijective j := by
    constructor
    · intro u v eq
      apply J.injective
      exact Subtype.ext (congrArg (fun z : LinearMap.ker p.toLinearMap => z.val) eq)
    · intro v
      obtain ⟨w,hw⟩ := J.surjective ⟨v.val,(realK v.val).mp v.property⟩
      exact ⟨w,Subtype.ext (congrArg (fun t : TangentSequence.Vertical (E := E) (B := B) f x => t.val) hw)⟩
  let e : Diffeomorph IU IF (Fiber f s) W ω :=
    ⟨slicedFiberComparison F over s,(fiber s).1,(fiber s).2⟩
  let dIncl := ChernConnection.mfderiv_real_of_holomorphic (k.fiberInclusion_mdifferentiableAt s hinv y)
  have dOnFiber : mfderiv IU IF e y =
      (ContinuousLinearMap.snd ℝ B V).comp (D.comp (mfderiv IU IX incl y)) := by
    change mfderiv IU IF (Prod.snd ∘ F ∘ incl) y = _
    rw [mfderiv_comp y (I' := IP) mdifferentiableAt_snd
      (((analytic x).mdifferentiableAt (by simp)).comp y dIncl.mdifferentiableAt),mfderiv_snd,
      mfderiv_comp y ((analytic x).mdifferentiableAt (by simp)) dIncl.mdifferentiableAt]
    rfl
  have equation : (fun v : LinearMap.ker p.toLinearMap => (D v.val).2) ∘ j = mfderiv IU IF e y := by
    funext w
    rw [dOnFiber,dIncl.mfderiv]
    exact rfl
  apply (Function.Bijective.of_comp_iff _ bijJ).mp
  rw [equation]
  exact bijective_mfderiv_of_diffeomorph (by simp) e y

variable [FiniteDimensional ℂ E]

/-- After restricting scalars on the Dolbeault total space, the
comparison is real analytic in both directions whenever the forward
map and the actual fiber comparisons are real analytic. -/
def analyticBundleComparison_of_slicedFiberDiffeomorphisms
    (hinv : k.InverseHolomorphic) (F : X ≃ₜ S × W) (over : ∀ x, (F x).1 = f x)
    (analytic : ContMDiff IX IP ω F) (fiber : SlicedFiberComparisonIsAnalytic (V := V) k F over) :
    Diffeomorph IX IP X (S × W) ω := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact analyticBundleComparison f F over analytic (realProjection_surjective_of_adaptedAtlas k)
    (verticalDerivative_bijective_of_slicedFiberComparison k hinv F over analytic fiber)

/-- The version using the actual Betti invariant charts and the
fiberwise nonabelian Hodge diffeomorphisms of Lemma 6.31. -/
def analyticBundleComparison_of_invariantBetti_and_slicedFibers
    {C ι : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
    [Fintype ι] [DecidableEq ι] [FiniteDimensional ℂ B] [FiniteDimensional ℝ V]
    (hinv : k.InverseHolomorphic) (F : X ≃ₜ S × W) (over : ∀ x, (F x).1 = f x)
    {H : Subgroup (Matrix ι ι ℂ)ˣ} {g : ℕ}
    (localData : ∀ x, InvariantBettiComparisonAt (E := E) (B := B) (V := V) F x H g C)
    (fiber : SlicedFiberComparisonIsAnalytic (V := V) k F over) : Diffeomorph IX IP X (S × W) ω := by
  letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  exact analyticBundleComparison_of_slicedFiberDiffeomorphisms k hinv F over
    (fun x => (localData x).contMDiffAt) fiber

end Fibers

section HolomorphicSubmersion

variable {E B X S : Type u} {V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [TopologicalSpace W] [ChartedSpace V W]
  {C ι : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
  [Fintype ι] [DecidableEq ι]
  {H : Subgroup (Matrix ι ι ℂ)ˣ} {g : ℕ}
  {f : X → S}

local notation "IX" => 𝓘(ℝ,E)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)

/-- On a holomorphic submersion the atlas used to test the fiberwise
comparison comes from the submersion theorem. -/
def analyticBundleComparison_of_invariantBetti_and_holomorphicSubmersion
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))
    (F : X ≃ₜ S × W) (over : ∀ x, (F x).1 = f x)
    (localData : ∀ x, InvariantBettiComparisonAt (E := E) (B := B) (V := V) F x H g C)
    (fiber : SlicedFiberComparisonIsAnalytic (V := V) (Submersion.submersionAtlas hf surj) F over) :
    Diffeomorph IX IP X (S × W) ω :=
  analyticBundleComparison_of_invariantBetti_and_slicedFibers (Submersion.submersionAtlas hf surj)
    (Submersion.submersionAtlas_inverseHolomorphic hf surj) F over localData fiber

variable {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Y] [ChartedSpace D Y]

/-- The local smooth bundle isomorphism of Lemma 6.31. The marked de
Rham chart and the fiberwise nonabelian Hodge comparisons are geometric
inputs. The Dolbeault fiber atlas and the total inverse are constructed. -/
def smoothRelativeModuliComparison_of_markedBetti
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))
    (deRhamProjection : Y → S)
    (marked : Diffeomorph 𝓘(ℝ,D) IP Y (S × W) ω)
    (markedOver : ∀ y, (marked y).1 = deRhamProjection y)
    (F : X ≃ₜ S × W) (over : ∀ x, (F x).1 = f x)
    (localData : ∀ x, InvariantBettiComparisonAt (E := E) (B := B) (V := V) F x H g C)
    (fiber : SlicedFiberComparisonIsAnalytic (V := V) (Submersion.submersionAtlas hf surj) F over) :
    {e : Diffeomorph IX 𝓘(ℝ,D) X Y ∞ // ∀ x, deRhamProjection (e x) = f x} := by
  let analytic := (analyticBundleComparison_of_invariantBetti_and_holomorphicSubmersion
    hf surj F over localData fiber).trans marked.symm
  refine ⟨⟨analytic.toEquiv,analytic.contMDiff.of_le (by simp),analytic.symm.contMDiff.of_le (by simp)⟩,?_⟩
  intro x
  change deRhamProjection (marked.symm (F x)) = f x
  rw [← markedOver,marked.apply_symm_apply,over]

end HolomorphicSubmersion

section Gluing

open TopologicalSpace

variable {E D X Y S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace D Y]

local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,D)

/-- The local smooth comparisons patch to the given global
homeomorphism over the base. The inverse restrictions are forced by
the forward restriction identities. -/
def smoothRelativeModuliComparison_of_localComparisons
    (f : X → S) (g : Y → S) (F : X ≃ₜ Y) (over : ∀ x, g (F x) = f x)
    (charts : ∀ x : X, ∃ (src : Opens X) (dst : Opens Y) (e : Diffeomorph IX IY src dst ∞),
      x ∈ src ∧ ∀ z : src, (e z).val = F z.val) :
    {e : Diffeomorph IX IY X Y ∞ // ∀ x, g (e x) = f x} := by
  have forward : ContMDiff IX IY ∞ F := by
    intro x
    obtain ⟨src,dst,e,hx,eq⟩ := charts x
    let point : src := ⟨x,hx⟩
    have same : (fun z : src => (e z).val) = fun z : src => F z.val := funext eq
    have h := ((contMDiff_subtype_val (U := dst)).comp e.contMDiff) point
    change ContMDiffAt IX IY ∞ (fun z : src => (e z).val) point at h
    rw [same] at h
    exact contMDiffAt_subtype_iff.mp h
  have backward : ContMDiff IY IX ∞ F.symm := by
    intro y
    obtain ⟨src,dst,e,hx,eq⟩ := charts (F.symm y)
    let point := e ⟨F.symm y,hx⟩
    have pointEq : point.val = y := (eq ⟨F.symm y,hx⟩).trans (F.apply_symm_apply y)
    have same : (fun z : dst => (e.symm z).val) = fun z : dst => F.symm z.val := by
      funext z
      apply F.injective
      exact (eq (e.symm z)).symm.trans
        ((congrArg Subtype.val (e.apply_symm_apply z)).trans (F.apply_symm_apply z.val).symm)
    have h := ((contMDiff_subtype_val (U := src)).comp e.symm.contMDiff) point
    change ContMDiffAt IY IX ∞ (fun z : dst => (e.symm z).val) point at h
    rw [same] at h
    have h' := contMDiffAt_subtype_iff.mp h
    simpa only [pointEq] using h'
  exact ⟨⟨F.toEquiv,forward,backward⟩,over⟩

end Gluing

end NonlinearHodge.PaperGeometry.SemisimpleEnergy