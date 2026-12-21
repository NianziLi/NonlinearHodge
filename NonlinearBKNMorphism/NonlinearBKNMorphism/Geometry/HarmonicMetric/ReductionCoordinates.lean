import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionScalar

/-!
# Product coordinates of the reduced associated bundle

The orbit law gives a unique fiber coordinate in any local section of
the reduction. Smoothness follows from local quotient representatives.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


open Coupling.Global
open private smooth_action from NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionScalar
open private secondAxis underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

structure FiberChart where
  U : Set S.carrier
  op : IsOpen U
  sectionMap : S.carrier → R
  section_smooth : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ sectionMap s
  coord : X → Y
  smooth : ∀ x, Q.f x ∈ U → ContMDiffAt 𝓘(ℝ,S.model × E) 𝓘(ℝ,E) ∞ coord x
  inverse : ∀ x, Q.f x ∈ U → Q.q (i.inc (sectionMap (Q.f x)),coord x) = x
  frame : ∀ r, i.bundle.proj r ∈ U → ∃ k : J, ∀ y, coord (Q.q (i.inc r,y)) = i.hom k • y

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X] [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]

omit [IsManifold 𝓘(ℂ,S.model × E) 1 X] in
theorem fiberChart_exists (x : X) : ∃ c : FiberChart Q i, Q.f x ∈ c.U := by
  obtain ⟨O,s,τ,ho,hx,hs,hτ⟩ := i.bundle.frames (Q.f x)
  choose b u hb using representative Q i
  let a := fun z => i.hom (τ (b z)) • u z
  have he (z : X) (hz : Q.f z ∈ O) : Q.q (i.inc (s (Q.f z)),a z) = z := by
    have h : Q.f z = i.bundle.proj (b z) :=
      (congrArg Q.f (hb z).symm).trans ((Q.over _ _).trans (i.over _))
    refine Eq.trans ?_ (hb z)
    apply (same_representative Q i _ _ _ _).mpr
    exact ⟨τ (b z),by rw [h]; exact (hτ _ (h ▸ hz)).1.symm,rfl⟩
  have hv (r : R) (hr : i.bundle.proj r ∈ O) (y : Y) :
      a (Q.q (i.inc r,y)) = i.hom (τ r) • y := by
    have h := he (Q.q (i.inc r,y)) (by rwa [Q.over,i.over])
    rw [Q.over,i.over] at h
    obtain ⟨k,hk,hk'⟩ := (same_representative Q i _ _ _ _).mp h
    have h' : τ r = k := (congrArg τ hk).trans ((hs _ hr).2.2 k)
    rw [h',hk']
  refine ⟨⟨O,ho,s,fun t ht => (hs _ ht).2.1,a,?_,he,fun r hr => ⟨τ r,hv r hr⟩⟩,hx⟩
  intro z hz
  obtain ⟨r,y,hr,hy,h⟩ := smooth_representative Q i z
  have hπ : ∀ᶠ t in 𝓝 z, i.bundle.proj (r t) ∈ O := by
    filter_upwards [h,(Q.holF z).continuousAt.eventually (ho.eventually_mem hz)] with t ht hu
    rwa [← i.over,← Q.over _ (y t),ht]
  have h₁ := ((hτ _ hπ.self_of_nhds).2).comp z hr
  have h₂ := (i.homSmooth _).comp z h₁
  refine ((smooth_action Q _).comp z (h₂.prodMk hy)).congr_of_eventuallyEq ?_
  filter_upwards [h,hπ] with t ht ht'
  exact (congrArg a ht.symm).trans (hv _ ht' _)

omit [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 Y] [IsManifold 𝓘(ℂ,S.model × E) 1 X] in
theorem fiber_linear (r : R) (y : Y) (v : E) :
    D E A (fun z => Q.q (i.inc r,z)) y (Complex.I • v) =
      Complex.I • D E A (fun z => Q.q (i.inc r,z)) y v := by
  have h := (secondAxis (Q.holQ (i.inc r,y))).1
  exact (underlyingDerivative h _).trans ((map_smul _ _ _).trans
    (congrArg (Complex.I • ·) (underlyingDerivative h v).symm))

namespace FiberChart

variable {Q i} (c : FiberChart Q i)

omit [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [IsManifold 𝓘(ℂ,E) 1 Y] in
theorem inverse_D (x : X) (hx : Q.f x ∈ c.U) (v : S.model × E)
    (hv : D A B Q.f x v = 0) :
    D E A (fun z => Q.q (i.inc (c.sectionMap (Q.f x)),z)) (c.coord x)
        (D A E c.coord x v) = v := by
  let b := i.inc ∘ c.sectionMap
  let m := b ∘ Q.f
  have hf := ((smooth_of_complex (holomorphic_smooth Q.holF)) x).mdifferentiableAt (by simp)
  have hb := ((i.smooth _).comp _ (c.section_smooth _ hx)).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,T) m x := hb.comp x hf
  have hzero : D A T m x v = 0 := by
    refine (DFunLike.congr_fun (mfderiv_comp x hb hf) v).trans ?_
    change D B T b (Q.f x) (D A B Q.f x v) = _
    rw [hv,map_zero]
  have hd := (c.smooth x hx).mdifferentiableAt (by simp)
  have hq := (Q.smoothQ (m x,c.coord x)).mdifferentiableAt (by simp)
  have eq : Q.q ∘ (fun t => (m t,c.coord t)) =ᶠ[𝓝 x] id := by
    filter_upwards [hf.continuousAt.eventually (c.op.eventually_mem hx)] with z hz
    exact c.inverse z hz
  have he := (hq.hasMFDerivAt.comp x (hm.hasMFDerivAt.prodMk hd.hasMFDerivAt)).mfderiv
  rw [eq.mfderiv_eq,mfderiv_id] at he
  have hv' : productD ℝ T E A Q.q (m x) (c.coord x)
      (D A T m x v,D A E c.coord x v) = v := (DFunLike.congr_fun he v).symm
  rw [hzero,(secondAxis hq).2] at hv'
  exact hv'

end FiberChart

end NonlinearBKNMorphism.Polarized.Principal
