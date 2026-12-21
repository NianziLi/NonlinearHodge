import NonlinearBKNMorphism.Algebra.LieTheory.CompactFormProductRetraction
import NonlinearBKNMorphism.Algebra.LieTheory.UniversalGroupLifts
import NonlinearBKNMorphism.Algebra.LieTheory.HolomorphicOperatorAtlas
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Associated bundles,
Definition 2.34, source line 1051. This is the simply connected integration
step in the finite central covering argument.

The Killing form gives the innerness of derivations. The operator atlas on
the universal cover has the original Lie bracket in its identity chart.
The prescribed compact real form is then integrated by the compact-form
product retraction theorem. Simple connectedness descends to its retract.
-/

noncomputable section
open Set Filter Topology TopologicalSpace LieAlgebra
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open ComplexFiberBundle.Algebra.LieGroups.CompactIntegration
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration

universe u

/-- A norm chosen from a finite basis. This permits an algebraic input
Lie algebra without any additional topological hypotheses. -/
abbrev basisNorm (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    NormedAddCommGroup L :=
  NormedAddCommGroup.induced L _ (Module.finBasis ℂ L).equivFun.toLinearMap.toAddMonoidHom
    (Module.finBasis ℂ L).equivFun.injective

abbrev basisSpace (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    letI := basisNorm L
    NormedSpace ℂ L :=
  NormedSpace.induced ℂ L _ (Module.finBasis ℂ L).equivFun.toLinearMap

/-- The continuous bilinear bracket of the algebra in its finite-dimensional topology. -/
def bracketMap (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    letI := basisNorm L
    letI := basisSpace L
    L →L[ℂ] COp L := by
  letI := basisNorm L
  letI := basisSpace L
  let b : L →ₗ[ℂ] COp L := {
    toFun := fun x => LinearMap.toContinuousLinearMap (LieAlgebra.ad ℂ L x)
    map_add' := fun x y => ContinuousLinearMap.ext fun z => add_lie x y z
    map_smul' := fun t x => ContinuousLinearMap.ext fun y =>
      DFunLike.congr_fun (map_smul (LieAlgebra.ad ℂ L) t x) y }
  exact b.toContinuousLinearMap

private theorem innerDirections (L : Type u) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] :
    letI := basisNorm L
    letI := basisSpace L
    ∀ U : Submodule ℝ L, RealForm (bracketMap L) U →
      Function.Injective (bracketMap L) ∧
      ∀ D : COp L, (∀ x y, D (bracketMap L x y) =
        bracketMap L (D x) y + bracketMap L x (D y)) → ∃ x, bracketMap L x = D := by
  letI := basisNorm L
  letI := basisSpace L
  exact fun U form => by
    let K := killingForm ℂ L
    let A := LieAlgebra.ad ℂ L
    have real (x : L) (hx : x ∈ U) (y : L) (hy : y ∈ U) : (K x y).im = 0 :=
      form.realPair x hx y hy
    have negative (x : L) (hx : x ∈ U) (ne : x ≠ 0) : (K x x).re < 0 :=
      form.negative x hx ne
    have radical (z : L) (hz : ∀ y, K z y = 0) : z = 0 := by
      obtain ⟨⟨x,y⟩,h,_⟩ := form.direct z
      change z = x.val + Complex.I • y.val at h
      subst z
      have eq (v : L) : K x.val v + Complex.I * K y.val v = 0 := by
        simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
          using hz v
      have ex : x.val = 0 := by
        by_contra ne
        apply ne_of_lt (negative x.val x.property ne)
        simpa [Complex.mul_re,real y.val y.property x.val x.property] using
          congrArg Complex.re (eq x.val)
      have ey : y.val = 0 := by
        by_contra ne
        apply ne_of_lt (negative y.val y.property ne)
        simpa [Complex.mul_im,real x.val x.property y.val y.property] using
          congrArg Complex.im (eq y.val)
      rw [ex,ey,smul_zero,add_zero]
    have injK : Function.Injective K := by
      intro x y h
      apply sub_eq_zero.mp
      apply radical
      intro z
      rw [map_sub,h,sub_self,LinearMap.zero_apply]
    have inj : Function.Injective (bracketMap L) := by
      intro x y h
      have e : A x = A y := LinearMap.ext fun z => DFunLike.congr_fun h z
      apply injK
      apply LinearMap.ext
      intro z
      change LinearMap.trace ℂ L (A x * A z) = LinearMap.trace ℂ L (A y * A z)
      rw [e]
    refine ⟨inj,?_⟩
    intro D hD
    have onto : Function.Surjective K := by
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp injK
      exact (Module.finBasis ℂ L).toDualEquiv.finrank_eq
    let t : L →ₗ[ℂ] ℂ := {
      toFun := fun x => LinearMap.trace ℂ L (D.toLinearMap * A x)
      map_add' := by intro x y; rw [map_add,mul_add,map_add]
      map_smul' := by
        intro c x
        simp only [map_smul,mul_smul_comm,RingHom.id_apply] }
    obtain ⟨w,hw⟩ := onto t
    let T : Module.End ℂ L := D.toLinearMap - A w
    have trZero (z : L) : LinearMap.trace ℂ L (T * A z) = 0 := by
      change LinearMap.trace ℂ L ((D.toLinearMap - A w) * A z) = 0
      rw [sub_mul,map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hw.symm z)
    have deriv (x y : L) : D ⁅x,y⁆ = ⁅D x,y⁆ + ⁅x,D y⁆ := hD x y
    have derivT (x y : L) : T ⁅x,y⁆ = ⁅T x,y⁆ + ⁅x,T y⁆ := by
      change D ⁅x,y⁆ - ⁅w,⁅x,y⁆⁆ = ⁅D x - ⁅w,x⁆,y⁆ + ⁅x,D y - ⁅w,y⁆⁆
      rw [deriv,leibniz_lie w x y,sub_lie,lie_sub]
      abel
    have comm (x : L) : A (T x) = T * A x - A x * T := by
      apply LinearMap.ext
      intro y
      change ⁅T x,y⁆ = T ⁅x,y⁆ - ⁅x,T y⁆
      rw [derivT,add_sub_cancel_right]
    have adComm (x y : L) : A ⁅x,y⁆ = A x * A y - A y * A x := by
      apply LinearMap.ext
      intro z
      change ⁅⁅x,y⁆,z⁆ = ⁅x,⁅y,z⁆⁆ - ⁅y,⁅x,z⁆⁆
      exact eq_sub_iff_add_eq.mpr (leibniz_lie x y z).symm
    have cyclic (R S : Module.End ℂ L) :
        LinearMap.trace ℂ L (R * S) = LinearMap.trace ℂ L (S * R) := by
      rw [LinearMap.trace_mul_comm]
    have killT (x y : L) : K (T x) y = 0 := by
      change LinearMap.trace ℂ L (A (T x) * A y) = 0
      rw [comm,sub_mul,map_sub,mul_assoc (A x) T (A y),cyclic (A x) (T * A y),
        mul_assoc T (A x) (A y),mul_assoc T (A y) (A x),← map_sub,← mul_sub,← adComm]
      exact trZero _
    refine ⟨w,ContinuousLinearMap.ext fun x => ?_⟩
    have h : D x - ⁅w,x⁆ = 0 := radical (T x) (killT x)
    exact (sub_eq_zero.mp h).symm

private theorem transportSemisimplicity (L : Type u) (r s : LieRing L)
    (a : letI := r; LieAlgebra ℂ L) (b : letI := s; LieAlgebra ℂ L)
    (ha : r.toAddCommGroup = s.toAddCommGroup)
    (hb : ∀ x y : L, (letI := r; ⁅x,y⁆) = (letI := s; ⁅x,y⁆))
    (hs : ∀ (t : ℂ) (x : L), (letI := r; letI := a; t • x) =
      (letI := s; letI := b; t • x))
    (ss : letI := r; letI := a; LieAlgebra.IsSemisimple ℂ L) :
    letI := s
    letI := b
    LieAlgebra.IsSemisimple ℂ L := by
  have he : r.toBracket = s.toBracket :=
    congrArg (@Bracket.mk L L) (funext fun x => funext fun y => hb x y)
  have eq : r = s := by
    cases r
    cases s
    dsimp only at ha he
    cases ha
    cases he
    rfl
  subst s
  letI := r
  have hm : a.toModule = b.toModule := by
    apply Module.ext
    exact funext fun t => funext fun x => hs t x
  have e : a = b := by
    cases a
    cases b
    dsimp only at hm
    cases hm
    rfl
  subst b
  exact ss

open scoped unitInterval in
private theorem retractSimplyConnected (G : ComplexManifold.{u}) [Group G.carrier]
    [SimplyConnectedSpace G.carrier]
    {B : G.model →L[ℂ] COp G.model} {V : Submodule ℝ G.model} {P : Subgroup G.carrier}
    (h : CompactRealization G B V P) : SimplyConnectedSpace P := by
  obtain ⟨L,hd,_⟩ := h.2.2.2.2
  obtain ⟨t,hm,hi⟩ : ∃ t : I, (∀ x : G.carrier, L (x,t) ∈ P) ∧
      ∀ x : P, L (x.val,t) = x.val := by
    rcases hd with ⟨h₀,h₁,h₂⟩
    first
    | refine ⟨1,?_,?_⟩
      · intro x; solve_by_elim
      · intro x; solve_by_elim [x.property]
    | refine ⟨0,?_,?_⟩
      · intro x; solve_by_elim
      · intro x; solve_by_elim [x.property]
  let r : G.carrier → P := fun x => ⟨L (x,t),hm x⟩
  have cr : Continuous r :=
    (L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  exact simplyConnectedRetract Subtype.val r continuous_subtype_val cr
    (fun x => Subtype.ext (hi x))

/-- Simply connected complex integration with a prescribed compact real form.
`RealForm` expresses the real direct decomposition, bracket closure and
negative real Killing form. `CompactRealization` supplies the compact connected
real Lie subgroup, the differential of inclusion with image `V`, and the
strong deformation retraction (including its torus products). The equality
of sets specifies the image of the original real form under `j`. -/
theorem integrateCompactRealForm (L : Type u) [r : LieRing L] [a : LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [ss : LieAlgebra.IsSemisimple ℂ L] :
    letI := basisNorm L
    letI := basisSpace L
    ∀ U : Submodule ℝ L, RealForm (bracketMap L) U →
      ∃ (S : ComplexManifold.{u}) (_ : Group S.carrier)
        (_ : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier),
        letI : IsTopologicalGroup S.carrier := {
          continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous
          continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous }
        letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
        letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
        ConnectedSpace S.carrier ∧ SimplyConnectedSpace S.carrier ∧ SemisimpleAtIdentity S ∧
        ∃ (j : L ≃ₗ⁅ℂ⁆ GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier)
          (B : S.model →L[ℂ] COp S.model) (V : Submodule ℝ S.model) (P : Subgroup S.carrier),
          (∀ x y : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier,
            B x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier)) ∧
          (V : Set S.model) = (fun x : L => (j x : S.model)) '' (U : Set L) ∧
          RealForm B V ∧ CompactRealization S B V P ∧ SimplyConnectedSpace P := by
  letI := basisNorm L
  letI := basisSpace L
  letI : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
  exact fun U form => by
    let D := bracketMap L
    obtain ⟨inj,inner⟩ := innerDirections L U form
    have leib (x y z : L) : D x (D y z) = D (D x y) z + D y (D x z) :=
      leibniz_lie x y z
    obtain ⟨Q,hQ,H,th,gh,topH,pcH,⟨C⟩⟩ := automorphismComponent D inj leib inner
    letI : TopologicalSpace H := th
    letI : Group H := gh
    letI : IsTopologicalGroup H := topH
    letI : PathConnectedSpace H := pcH
    obtain ⟨X,tx,gx,topX,scX,⟨A⟩⟩ := liftOperatorChart C
    letI : TopologicalSpace X := tx
    letI : Group X := gx
    letI : IsTopologicalGroup X := topX
    letI : SimplyConnectedSpace X := scX
    obtain ⟨sep,count⟩ := chartSeparationAndCountability A.chart A.mem
    letI : T2Space X := sep
    letI : SecondCountableTopology X := count
    obtain ⟨atlas,lg,hbr⟩ := operatorLieGroup D Q hQ leib A
    letI : ChartedSpace L X := atlas
    letI : LieGroup 𝓘(ℂ,L) ⊤ X := lg
    letI : LieGroup 𝓘(ℂ,L) ∞ X := inferInstance
    let S : ComplexManifold.{u} := { carrier := X, model := L }
    letI : Group S.carrier := gx
    letI : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier := lg
    letI : IsTopologicalGroup S.carrier := topX
    letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
    letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
    letI : SimplyConnectedSpace S.carrier := scX
    let T := GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier
    have hb : ∀ x y : T, D x y = (⁅x,y⁆ : T) := hbr
    have semisimple : SemisimpleAtIdentity S := by
      exact transportSemisimplicity L r (inferInstanceAs (LieRing T))
        a (inferInstanceAs (LieAlgebra ℂ T)) rfl (fun x y => hb x y)
        (fun _ _ => rfl) ss
    let j : L ≃ₗ⁅ℂ⁆ T := {
      toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {x y} => hb x y }
    obtain ⟨B,hB,_,prescribed⟩ := compactFormProductRetraction S semisimple
    have beq : B = D := by
      apply ContinuousLinearMap.ext
      intro x
      apply ContinuousLinearMap.ext
      intro y
      exact (hB x y).trans (hb x y).symm
    have real : RealForm B U := by rw [beq]; exact form
    obtain ⟨P,hP⟩ := prescribed U real
    have sp : SimplyConnectedSpace P := retractSimplyConnected S hP
    refine ⟨S,gx,lg,inferInstance,scX,semisimple,j,B,U,P,hB,?_,real,hP,sp⟩
    ext x
    constructor
    · intro hx
      exact ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy

end ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration
end
