import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdQuotient
import NonlinearBKNMorphism.Geometry.ClassicalBundles.GeneralPrincipalBracket

/-!
# Translating the exponential section chart

Differentiate the identity u(t) exp(y) exp(z) = u(t) exp(m(y,z)).
In particular, the invariant vector fields used in the exponential
calculation are the coordinates of actual translated tangent vectors.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

variable (s : S.carrier) (i : Frame D s)

local notation "c" => exponentialFrame D
local notation "expSec" => exponentialSection D s i

private def rightProduct (z : G.model) (x : S.carrier × G.model) :=
  (x.1,(c).mul (x.2,z))

private theorem rightProduct_germ (z : G.model) (hz : z ∈ expDomain D) :
    (fun p => D.right p ((exponential D).e z)) ∘ expSec =ᶠ[𝓝 (s,0)] expSec ∘ rightProduct D z := by
  let _ := principalLieGroup D
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup C ∞
  let q := exponential D
  have hd : ContinuousAt (fun x : S.carrier × G.model => q.e x.2 * q.e z) (s,0) :=
    ((q.hol.continuous.comp continuous_snd).mul continuous_const).continuousAt
  have hm : q.e 0 * q.e z ∈ q.e.target := by
    rw [q.zero,one_mul]
    exact hz.2.1
  filter_upwards [hd.eventually (q.e.open_target.eventually_mem hm)] with x hx
  change D.right (D.right (i.sec x.1) (q.e x.2)) (q.e z) =
    D.right (i.sec x.1) (q.e (q.e.symm (q.e x.2 * q.e z)))
  rw [D.right_mul,q.e.right_inv hx]

private theorem expDiff {z : G.model} (hz : z ∈ expDomain D) :
    MDifferentiableAt L J expSec (s,z) :=
  ((smooth_expSection D s i).contMDiffAt
    ((i.open_dom.prod (expDomain_open D)).mem_nhds ⟨i.mem,hz⟩)).mdifferentiableAt (by simp)

set_option maxHeartbeats 900000 in
theorem translated_velocity (v : S.model) (a : G.model) :
    ∀ᶠ z in 𝓝 (0 : G.model),
      mfderiv L J expSec (s,z) (v,invariant c a z) =
        mfderiv J J (fun p => D.right p ((exponential D).e z)) (i.sec s)
          (chartVelocity D s i v a) := by
  have ht : Tendsto (fun z : G.model => ((0 : G.model),z)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [(expDomain_open D).eventually_mem (expDomain_zero D),
    (c).left,ht.eventually ((c).smooth.eventually (by decide))] with z hz he hd
  have h₀ : rightProduct D z (s,0) = (s,z) := Prod.ext rfl he
  have h₁ : HasFDerivAt (fun y : G.model => (y,z))
      ((ContinuousLinearMap.id ℂ G.model).prod (0 : G.model →L[ℂ] G.model)) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) _).prodMk (hasFDerivAt_const _ _)
  have h₂ := (hd.differentiableAt (by decide)).hasFDerivAt.comp
    (f := fun y : G.model => (y,z)) 0 h₁
  have h₃ : HasMFDerivAt K K (fun y => (c).mul (y,z)) 0 _ :=
    (h₂.restrictScalars ℝ).hasMFDerivAt
  have h₄ : HasMFDerivAt L L (rightProduct D z) (s,0) _ :=
    (hasMFDerivAt_fst (I := B) (I' := K) (s,0)).prodMk
      (h₃.comp (f := @Prod.snd S.carrier G.model) (s,(0 : G.model)) (hasMFDerivAt_snd (I := B) (I' := K) (s,0)))
  have h₅ : MDifferentiableAt L J expSec (rightProduct D z (s,0)) := by
    rw [h₀]
    exact expDiff D s i hz
  have h₆ := (h₅.hasMFDerivAt.comp (s,0) h₄).congr_of_eventuallyEq
    (rightProduct_germ D s i z hz)
  let r := fun p : P => D.right p ((exponential D).e z)
  have h₇ := mfderiv_comp (s,(0 : G.model))
    ((right_smooth D ((exponential D).e z)).mdifferentiable (by simp) ((expSec) (s,0)))
    (expDiff D s i (expDomain_zero D))
  have h := DFunLike.congr_fun (h₆.mfderiv.symm.trans h₇) (v,a)
  change (mfderiv L J expSec (rightProduct D z (s,0)) : S.model × G.model →L[ℝ] E)
    (v,invariant c a z) =
      (mfderiv J J r ((expSec) (s,0)) : E →L[ℝ] E) (mfderiv L J expSec (s,0) (v,a)) at h
  rw [h₀,exponentialSection_zero] at h
  exact h.trans (congrArg (mfderiv J J r (i.sec s)) (exponentialSection_velocity D s i v a))

end NonlinearBKNMorphism.ClassicalBundles.Principal
