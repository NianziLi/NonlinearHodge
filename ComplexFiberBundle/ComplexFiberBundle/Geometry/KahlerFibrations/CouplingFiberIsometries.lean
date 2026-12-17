import ComplexFiberBundle.Geometry.KahlerFibrations.ReductionConnection
import ComplexFiberBundle.Geometry.KahlerFibrations.CouplingCore
import ComplexFiberBundle.Geometry.KahlerFibrations.ReductionQuotientAtlas
import ComplexFiberBundle.Geometry.KahlerFibrations.OrthogonalAssociatedLift
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberFrameBiholomorphism
import ComplexFiberBundle.Geometry.KahlerFibrations.ScalarInCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open NzLean.RelativelyKahlerFibrations.DescendedCurvatureFormula
open NzLean.RelativelyKahlerFibrations.ChernCouplingTypeOneOne
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Coupling

open Reduction
open private horizontalImage from ComplexFiberBundle.Geometry.ChernConnections.ChernCouplingTypeOneOne

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000


variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [LieGroup 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {i : Reduction.WeakReduction π J K D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

/-- The complex rotation of every embedded horizontal vector is tangent
to the reduction. This is the inclusion of the prescribed horizontal spaces
in the intersection of the tangent space and its complex rotation. -/
def HorizontalInIntersection (i : WeakReduction π J K D R)
    (AK : PrincipalConnection i.bundle) : Prop :=
  ∀ (r : R) (v : D), AK.form r v = 0 →
    ∃ w : D, tangentD ℝ D P.model i.inc r w = Complex.I • tangentD ℝ D P.model i.inc r v

omit [FiniteDimensional ℝ K]
    [LieGroup 𝓘(ℝ,K) ∞ J] [FiniteDimensional ℝ D]
    [IsManifold 𝓘(ℝ,D) ∞ R] in
/-- For a connection with this horizontal distribution, the connection
form is forced by the real form and reproduction of vertical vectors. -/
theorem unitary_of_intersection {AK AK' : PrincipalConnection i.bundle}
    {A : PrincipalConnection π} (hsplit : i.split) (hA : Restricted i A AK')
    (h : HorizontalInIntersection i AK) : Restricted i A AK := by
  intro r v
  let L := tangentD ℝ K H.model (fun k : J => i.hom k) 1
  let V := AK.horizontal r (tangentD ℝ D S.model i.bundle.proj r v)
  obtain ⟨w,hw⟩ := h r V (AK.kills r _)
  unfold Restricted WeakReduction.di WeakReduction.dhom at hA
  have hL : L (AK'.form r w) = Complex.I • L (AK'.form r V) := by
    unfold L
    rw [← hA, ← hA,hw,map_smul]
  have hzero : AK'.form r V = 0 := by
    have hi : (AK'.form r w,0) = ((0,AK'.form r V) : K × K) := by
      apply hsplit.1
      simp only [map_zero,smul_zero,add_zero,zero_add]
      exact hL
    exact (congrArg Prod.snd hi).symm
  have hv := congrArg (AK'.form r) (AK.decompose r v)
  rw [map_add, AK'.reproduces,show AK'.form r _ = 0 from hzero, zero_add] at hv
  exact (hA r v).trans (congrArg L hv.symm)

/-- On the actual fiber of Q.f, use the complex atlas induced by any
principal frame p₀. Every reduced frame is an isometry for the restricted
form. A single scalar field on that fiber pulls back to the given field
for every reduced frame. -/
def FiberIsometries (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : WeakReduction π J K D R) (M : HamiltonianData (K := K) i.hom Y.model Y.carrier)
    (θ : X.carrier → Form X.model) (n : ℕ) (f : Y.carrier → ℝ) : Prop :=
  ∀ s : S.carrier, (∃ r : R, i.bundle.proj r = s) ∧
    ∀ (p₀ : P.carrier) (hp₀ : π.proj p₀ = s),
    letI : ChartedSpace Y.model {x : X.carrier // Q.f x = s} :=
      (frameHomeomorph Q p₀ s hp₀).chartedSpace
    let inc := (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier)
    let θs := pullAlong Y.model inc θ
    IsManifold 𝓘(ℂ,Y.model) ∞ {x : X.carrier // Q.f x = s} ∧
    MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,X.model) inc ∧
    ∃ k : {x : X.carrier // Q.f x = s} → ℝ, ScalarInCharts n θs k ∧
      ∀ (r : R) (hr : i.bundle.proj r = s),
        let j := frameHomeomorph Q (i.inc r) s ((i.over r).trans hr)
        (∀ y : Y.carrier, (j y).val = Q.q (i.inc r,y)) ∧
        MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) j ∧
        MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) j.symm ∧
        pullAlong Y.model j θs = M.form ∧ k ∘ j = f

omit [FiniteDimensional ℝ K]
    [LieGroup 𝓘(ℝ,K) ∞ J] [FiniteDimensional ℝ D]
    [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem PullsBack.fibers {AK : PrincipalConnection i.bundle}
    {M : HamiltonianData (K := K) i.hom Y.model Y.carrier} {θ : X.carrier → Form X.model}
    {n : ℕ} {f : Y.carrier → ℝ} (h : PullsBack Q i AK M θ) (hf : ScalarInCharts n M.form f) :
    FiberIsometries Q i M θ n f := by
  intro s
  obtain ⟨O,σ,_,_,hs,hσ,_⟩ := i.bundle.frames s
  have h₀ := (hσ s hs).1
  refine ⟨⟨σ s,h₀⟩,?_⟩
  intro p₀ hp₀
  let : ChartedSpace Y.model {x : X.carrier // Q.f x = s} :=
    (frameHomeomorph Q p₀ s hp₀).chartedSpace
  let inc := (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier)
  let θs := pullAlong Y.model inc θ
  obtain ⟨hm,hinc,hj⟩ := frame_biholomorphic Q p₀ s hp₀
  let j := fun (r : R) (hr : i.bundle.proj r = s) =>
    frameHomeomorph Q (i.inc r) s ((i.over r).trans hr)
  have he (r : R) (hr : i.bundle.proj r = s) : pullAlong Y.model (j r hr) θs = M.form := by
    funext y
    exact (pullAlong_comp ((hj _ ((i.over r).trans hr)).1 y) (hinc _) θ).trans
      (congrFun (h.frame r) y)
  have hsc (r : R) (hr : i.bundle.proj r = s) : ScalarInCharts n θs (f ∘ (j r hr).symm) :=
    hf.transport (j r hr) (hj _ _).1 (hj _ _).2 (he r hr)
  refine ⟨hm,hinc,_,hsc _ h₀,?_⟩
  intro r hr
  refine ⟨fun _ => rfl,(hj _ _).1,(hj _ _).2,he r hr,?_⟩
  change (f ∘ (j (σ s) h₀).symm) ∘ j r hr = f
  rw [(hsc _ h₀).unique (hsc r hr)]
  ext y
  simp

/-- For any Hamiltonian fiber, the coupling relation alone determines
a unique form. Its closedness, type, and vertical positivity follow from
the Chern connection, without a curvature or positivity hypothesis on X. -/
theorem coupling_descent [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : WeakReduction π J K D R) (hsplit : i.split) (AK : PrincipalConnection i.bundle)
    (h : HorizontalInIntersection i AK) (M : HamiltonianData (K := K) i.hom Y.model Y.carrier) :
    ∃ η : RelativeKahlerOn Q, PullsBack Q i AK M η.form ∧
      (∀ θ, PullsBack Q i AK M θ → θ = η.form) ∧
      ∃ L : ∀ x : X.carrier, TangentSequence.HorizontalLift
          (E := X.model) (B := S.model) Q.f x,
        OrthogonalLift S X Q.f η.form L ∧ RelativelyHolomorphic S X Q.f L := by
  have : IsManifold 𝓘(ℝ,P.model) ∞ P.carrier := realManifold P
  have : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := realManifold S
  have : IsManifold 𝓘(ℝ,H.model) ∞ H.carrier := realManifold H
  obtain ⟨_,A,AK',hA',_⟩ := i.horizontalConnection hsplit
  have hA := unitary_of_intersection (i := i) (A := A) (AK' := AK') hsplit hA' h
  have hh : ∀ r b, A.horizontal (i.inc r) b = i.di r (AK.horizontal r b) :=
    fun r b => (horizontalImage A AK i.inc (i.smooth.mdifferentiable (by simp)) i.over i.dhom
      (fun p u => (hA p u).symm) r b).symm
  obtain ⟨η,hη,hu⟩ := descent_in_atlases Q i hsplit A AK hA M
  exact ⟨η,hη,hu,orthogonal_associated_lift π i Q A AK hh η M.moment M.form hη⟩

/-- Descent of the coupling form and preservation of scalar curvature
under every frame of the reduction. The scalar field may vary on Y,
so this also covers different constants on different components. -/
theorem couplingFiberIsometries [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : WeakReduction π J K D R) (hsplit : i.split) (AK : PrincipalConnection i.bundle)
    (h : HorizontalInIntersection i AK) (M : HamiltonianData (K := K) i.hom Y.model Y.carrier)
    (n : ℕ) (f : Y.carrier → ℝ) (hf : ScalarInCharts n M.form f) :
    ∃ η : RelativeKahlerOn Q, PullsBack Q i AK M η.form ∧
      (∀ θ, PullsBack Q i AK M θ → θ = η.form) ∧
      FiberIsometries Q i M η.form n f ∧
      ∃ L : ∀ x : X.carrier, TangentSequence.HorizontalLift
          (E := X.model) (B := S.model) Q.f x,
        OrthogonalLift S X Q.f η.form L ∧ RelativelyHolomorphic S X Q.f L := by
  obtain ⟨η,hη,hu,hL⟩ := coupling_descent Q i hsplit AK h M
  have hp : PullsBack Q i AK M η.form := hη
  exact ⟨η,hη,hu,hp.fibers hf,hL⟩

omit [FiniteDimensional ℝ K]
    [LieGroup 𝓘(ℝ,K) ∞ J] [FiniteDimensional ℝ D]
    [IsManifold 𝓘(ℝ,D) ∞ R] in
/-- The cscK case. The constant on each fiber is the same constant c. -/
theorem FiberIsometries.cscK {M : HamiltonianData (K := K) i.hom Y.model Y.carrier}
    {θ : X.carrier → Form X.model} {n : ℕ} {c : ℝ}
    (h : FiberIsometries Q i M θ n (fun _ => c))
    (s : S.carrier) (p : P.carrier) (hp : π.proj p = s) :
    letI : ChartedSpace Y.model {x : X.carrier // Q.f x = s} :=
      (frameHomeomorph Q p s hp).chartedSpace
    ScalarInCharts n (pullAlong Y.model
      (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) θ) (fun _ => c) := by
  let : ChartedSpace Y.model {x : X.carrier // Q.f x = s} :=
    (frameHomeomorph Q p s hp).chartedSpace
  obtain ⟨r,hr⟩ := (h s).1
  obtain ⟨_,_,k,hk,hj⟩ := (h s).2 p hp
  let j := frameHomeomorph Q (i.inc r) s ((i.over r).trans hr)
  have he : k = fun _ => c := by
    funext x
    obtain ⟨y,rfl⟩ := j.surjective x
    exact congrFun (hj r hr).2.2.2.2 y
  rw [he] at hk
  exact hk

end ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
end
