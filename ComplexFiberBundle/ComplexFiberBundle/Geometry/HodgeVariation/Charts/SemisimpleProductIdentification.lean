import ComplexFiberBundle.Geometry.FlatBundles.FlatDifferentialAtlas

/-! # Identifying a map in horizontal product coordinates

The base projection and a submersive first integral supply all local
coordinates of the map. The product chart over the full fiber lets us
recover the map itself from these coordinates, including its continuity.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option maxHeartbeats 1400000

private theorem split_pair_bijective {E B Z : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B] [AddCommGroup Z] [Module ℂ Z]
    (d : E →ₗ[ℂ] B) (l : E →ₗ[ℂ] Z) (s : B →ₗ[ℂ] E)
    (right : ∀ b, d (s b) = b) (ker : LinearMap.ker l = LinearMap.range s)
    (onto : Function.Surjective l) : Function.Bijective (fun v => (d v, l v)) := by
  have kill (b : B) : l (s b) = 0 := by
    rw [← LinearMap.mem_ker, ker]
    exact LinearMap.mem_range_self s b
  constructor
  · intro u v he
    have hz : u - v ∈ LinearMap.range s := by
      rw [← ker, LinearMap.mem_ker, map_sub, show l u = l v from congrArg Prod.snd he, sub_self]
    obtain ⟨b, hb⟩ := hz
    have hzero : b = 0 := by
      rw [← right b, hb, map_sub, show d u = d v from congrArg Prod.fst he, sub_self]
    rw [hzero, map_zero] at hb
    exact sub_eq_zero.mp hb.symm
  · rintro ⟨b,z⟩
    obtain ⟨v, hv⟩ := onto z
    refine ⟨s (b - d v) + v, ?_⟩
    simp only [map_add, right, sub_add_cancel, kill, zero_add, hv]

universe u
variable {M X S Y : ComplexManifold.{u}} {ι : Type u}
  {p : M.carrier → S.carrier} {π : X.carrier → S.carrier}
  (σ : ∀ x, TangentSequence.HorizontalLift (E := M.model) (B := S.model) p x)
  {τ : ∀ y, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π y}
  (A : FlatCharts.HorizontalProducts X S Y π τ ι)

local notation "JM" => 𝓘(ℂ,M.model)
local notation "JX" => 𝓘(ℂ,X.model)
local notation "JS" => 𝓘(ℂ,S.model)
local notation "JY" => 𝓘(ℂ,Y.model)
local notation "JP" => ModelWithCorners.prod 𝓘(ℂ,S.model) 𝓘(ℂ,Y.model)

/-- A map over the base whose local fiber label is a holomorphic first
integral has bijective differential and identifies the two splittings. -/
theorem product_identification (F : M.carrier → X.carrier) (over : ∀ x, π (F x) = p x)
    {x : M.carrier} (i : ι) (hi : p x ∈ (A.chart i).baseSet) (q : M.carrier → Y.carrier)
    (he : q =ᶠ[𝓝 x] fun y => (A.chart i (F y)).2)
    (hp : MDifferentiableAt JM JS p x) (hq : MDifferentiableAt JM JY q x)
    (ker : LinearMap.ker (mfderiv JM JY q x).toLinearMap = LinearMap.range (σ x).val)
    (onto : Function.Surjective (mfderiv JM JY q x)) :
    MDifferentiableAt JM JX F x ∧ Function.Bijective (mfderiv JM JX F x) ∧
      ∀ μ : S.model, mfderiv JM JX F x ((σ x).val μ) = (τ (F x)).val μ := by
  let e := (A.chart i).toOpenPartialHomeomorph
  let m : M.carrier → S.carrier × Y.carrier := fun y => (p y, q y)
  have germ : F =ᶠ[𝓝 x] e.symm ∘ m := by
    filter_upwards [hp.continuousAt ((A.chart i).open_baseSet.mem_nhds hi), he] with y hy hq'
    have src : F y ∈ (A.chart i).source := (A.chart i).mem_source.mpr (by rw [over]; exact hy)
    have eq : e (F y) = m y :=
      Prod.ext (((A.chart i).proj_toFun _ src).trans (over y)) hq'.symm
    exact (e.left_inv src).symm.trans (congrArg e.symm eq)
  have hm : MDifferentiableAt JM JP m x := hp.prodMk hq
  have ht : m x ∈ e.target := (A.chart i).mem_target.mpr hi
  have de : e.MDifferentiable JX JP :=
    ⟨fun y hy => (A.forward i y hy).mdifferentiableWithinAt,
      fun z hz => (A.inverse i z hz).mdifferentiableWithinAt⟩
  have di := de.mdifferentiableAt_symm ht
  refine ⟨(di.comp x hm).congr_of_eventuallyEq germ, ?_, ?_⟩
  · have bij : Function.Bijective (mfderiv JM JP m x) := by
      unfold m
      rw [hp.mfderiv_prod hq]
      exact split_pair_bijective (mfderiv JM JS p x).toLinearMap
        (mfderiv JM JY q x).toLinearMap (σ x).val (σ x).property ker onto
    rw [germ.mfderiv_eq, mfderiv_comp x di hm]
    exact (de.symm.mfderiv_bijective ht).comp bij
  · intro μ
    have hz : mfderiv JM JY q x ((σ x).val μ) = 0 :=
      LinearMap.mem_ker.mp (ker.symm ▸ LinearMap.mem_range_self (σ x).val μ)
    have pair : mfderiv JM JP m x ((σ x).val μ) = (μ,0) := by
      unfold m
      rw [hp.mfderiv_prod hq]
      exact Prod.ext ((σ x).property μ) hz
    have hor := A.horizontal i (p x) hi (q x) μ
    have center : e.symm (p x, q x) = F x := germ.eq_of_nhds.symm
    change mfderiv JS JX (e.symm ∘ fun t => (t,q x)) (p x) μ =
      (τ (e.symm (p x,q x))).val μ at hor
    have ds : MDifferentiableAt JS JP (fun t => (t,q x)) (p x) :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    erw [mfderiv_comp_apply (f := fun t => (t, q x)) (p x) di ds,
      mfderiv_prod_left, center] at hor
    have chain := mfderiv_comp_apply x di hm ((σ x).val μ)
    rw [pair] at chain
    rw [germ.mfderiv_eq]
    exact chain.trans hor

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
