import ComplexFiberBundle.Geometry.PeriodMaps.CartesianFlatPullback

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold TensorProduct
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Submersion

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open MovingData LocalSheaf

variable {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T]

section Kernel
variable {f : X → S} (E D : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (p : Products f)

abbrev hodgeKernel (s : S) := LinearMap.ker (analyticToOxLinear E D hf p s)

/-- Regularity in the kernel uses the ambient holomorphic sections. -/
def kerReg : Reg (fun s => ↥(hodgeKernel E D hf p s)) :=
  fun s x => HReg E p s (fun t => (x t).val)

theorem kerReg_module : ModuleReg (OReg E) (kerReg E D hf p) where
  zero := (module_H E p).zero
  add s u v := (module_H E p).add s (fun t => (u t).val) (fun t => (v t).val)
  neg s u := (module_H E p).neg s (fun t => (u t).val)
  smul s a u := (module_H E p).smul s a (fun t => (u t).val)

/-- Every stalk kernel element extends to an actual local kernel section:
the coefficient image of any local lift has zero germ at the center. -/
theorem kerReg_good : Good (kerReg E D hf p) where
  congr := by
    intro s u v h hu
    exact (good_H E p).congr (h.mono fun t ht => congrArg Subtype.val ht) hu
  nearby := by
    intro s u hu
    exact (good_H E p).nearby (u := fun t => (u t).val) hu
  separated := by
    intro s u v hu hv he
    have hz := (good_H E p).separated (u := fun t => (u t).val)
      (v := fun t => (v t).val) hu hv (congrArg Subtype.val he)
    exact hz.mono fun t ht => Subtype.ext ht
  full := by
    classical
    intro s x
    obtain ⟨a,ha,he⟩ := (good_H E p).full s x.val
    have hz : ∀ᶠ t in 𝓝 s, a t ∈ hodgeKernel E D hf p t :=
      (good_ox E D hf).separated (analyticToOx_regular E D hf p s a ha)
        ((module_ox E D hf).zero s) (by rw [he]; exact x.property)
    let b : ∀ t, ↥(hodgeKernel E D hf p t) :=
      fun t => if h : a t ∈ hodgeKernel E D hf p t then ⟨a t,h⟩ else 0
    have hb (t) (h : a t ∈ hodgeKernel E D hf p t) : a t = (b t).val := by
      simp only [b,dite_eq_left h]
    exact ⟨b,(good_H E p).congr (hz.mono hb) ha,
      Subtype.ext ((hb s hz.self_of_nhds).symm.trans he)⟩

end Kernel

variable {E F D Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
variable (q : PullSquare f h e g) (p : Products f) (r : Products h)
    (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)

theorem flatGerm_mix (t : T) (m n : AnalyticStalk E (g t)) (x y : holomorphic E p (g t)) :
    flatGerm q p r hg t (m • x + n • y) =
      pullStalk E F g hg t m • flatGerm q p r hg t x +
      pullStalk E F g hg t n • flatGerm q p r hg t y := by
  obtain ⟨U,ht,a,d,ha,hd,u,v,w,ea,ed,hx,hy,hz,eq⟩ :=
    (mixed_actual p (analytic_local E) (analyticCoordinates E) analytic_ring
      (g t) m n x y _).mpr rfl
  apply (mixed_actual r (analytic_local F) (analyticCoordinates F) analytic_ring t _ _ _ _ _).mp
  let l := liftCode p.cont (analyticCoordinates E) (analyticCoordinates F)
    (AddMonoidHom.id ℂ) r.cont q.he q.hg q.comm (analytic_pull E F g hg) (V := U)
  refine ⟨along g q.hg U,ht,a ∘ g,d ∘ g,fun z h => analytic_pull E F g hg z a (ha _ h),
    fun z h => analytic_pull E F g hg z d (hd _ h),l u,l v,l w,
    pullStalk_repr E F g hg t m a ea,pullStalk_repr E F g hg t n d ed,
    congrArg (flatGerm q p r hg t) hx,congrArg (flatGerm q p r hg t) hy,
    congrArg (flatGerm q p r hg t) hz,?_⟩
  intro i
  funext z
  change w.rep (e i) (e z) =
    a (g (h z)) * u.rep (e i) (e z) + d (g (h z)) * v.rep (e i) (e z)
  rw [eq]
  simp only [mixFn,q.comm]

def flatGermLinear (t : T) :
    holomorphic E p (g t) →ₛₗ[pullStalk E F g hg t] holomorphic F r t where
  toFun := flatGerm q p r hg t
  map_add' x y := by
    simpa only [map_one,one_smul] using flatGerm_mix q p r hg t 1 1 x y
  map_smul' m x := by
    simpa only [map_zero,zero_smul,add_zero] using flatGerm_mix q p r hg t m 0 x x

def kernelGermLinear (t : T) :
    hodgeKernel E D hf p (g t) →ₛₗ[pullStalk E F g hg t] hodgeKernel F Z hh r t where
  toFun x := ⟨flatGerm q p r hg t x.val,by
    apply LinearMap.mem_ker.mpr
    rw [← flatGerm_commutes q p r hg hf hh he]
    rw [LinearMap.mem_ker.mp x.property,map_zero]⟩
  map_add' x y := Subtype.ext (map_add (flatGermLinear q p r hg t) x.val y.val)
  map_smul' a x := Subtype.ext (map_smulₛₗ (flatGermLinear q p r hg t) a x.val)

theorem kernelGerm_regular (t : T) (u : ∀ z, ↥(hodgeKernel E D hf p (g z)))
    (hu : inverse g (kerReg E D hf p) t u) :
    kerReg F Z hh r t (fun z => kernelGermLinear q p r hg hf hh he z (u z)) := by
  obtain ⟨v,hv,heq⟩ := hu
  exact flatGerm_regular q p r hg t (fun z => (u z).val)
    ⟨fun z => (v z).val,hv,heq.mono fun z hz => congrArg Subtype.val hz⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
