import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import NonlinearBKNMorphism.Geometry.ComplexBundles.Splittings

/-!
# Tangent sequence and adapted local splittings

For a map of complex manifolds, the projection below is its complex manifold
differential. On an adapted chart `e : X ⇌ V × S` over the base, the horizontal
lift is the derivative of the inverse chart with the vertical coordinate held
fixed. The chain rule gives a right inverse to the tangent projection. These
pointwise constructions apply, in particular, to finite-dimensional complex
manifolds. Existence of an adapted holomorphic atlas for a given submersion is
the local normal form input.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.TangentSequence

variable {E B X S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]

/-- The tangent projection in the holomorphic tangent sequence. -/
abbrev projection (f : X → S) (x : X) :=
  (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, B) f x).toLinearMap

abbrev Vertical (f : X → S) (x : X) := LinearMap.ker (projection (E := E) (B := B) f x)

/-- The fiber of Hom(f*TS,T_{X/S}), equivalently f*Ω_S ⊗ T_{X/S} in finite dimensions. -/
abbrev Coefficient (f : X → S) (x : X) :=
  TangentSpace 𝓘(ℂ, B) (f x) →ₗ[ℂ] Vertical (E := E) (B := B) f x

abbrev HorizontalLift (f : X → S) (x : X) :=
  Splittings.Splitting (projection (E := E) (B := B) f x)

/-- A germ of a complex-differentiable local section through x. -/
structure LocalSectionAt (f : X → S) (x : X) where
  lift : S → X
  through : lift (f x) = x
  differentiable : MDifferentiableAt 𝓘(ℂ, B) 𝓘(ℂ, E) lift (f x)
  rightInverse : f ∘ lift =ᶠ[𝓝 (f x)] id

variable {f : X → S} {x : X}

/-- Differentiating the local right inverse produces the linear splitting. -/
def splittingOfLocalSection (q : LocalSectionAt (E := E) (B := B) f x)
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, B) f x) :
    HorizontalLift (E := E) (B := B) f x :=
  ⟨(mfderiv 𝓘(ℂ, B) 𝓘(ℂ, E) q.lift (f x)).toLinearMap, by
    intro v
    have germDeriv := q.rightInverse.mfderiv_eq (I := 𝓘(ℂ, B)) (I' := 𝓘(ℂ, B))
    change mfderiv 𝓘(ℂ, E) 𝓘(ℂ, B) f x ((mfderiv 𝓘(ℂ, B) 𝓘(ℂ, E) q.lift (f x)) v) = v
    rw [← mfderiv_comp_apply_of_eq (f x) hf q.differentiable q.through, germDeriv, mfderiv_id]
    rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Local normal form of the holomorphic submersion over the base.
In the notation of the paper this uses coordinates on the fiber while
retaining the base point itself as second coordinate. -/
structure AdaptedChart (f : X → S) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  chart : OpenPartialHomeomorph X (V × S)
  adapted : ∀ y ∈ chart.source, (chart y).2 = f y
  holChart : ∀ y ∈ chart.source,
    MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, V).prod 𝓘(ℂ, B)) chart y
  holInverse : ∀ z ∈ chart.target,
    MDifferentiableAt (𝓘(ℂ, V).prod 𝓘(ℂ, B)) 𝓘(ℂ, E) chart.symm z

namespace AdaptedChart

variable (a : AdaptedChart (E := E) (B := B) f V)

/-- Complex differentiability of f follows on the chart from f = snd ∘ chart. -/
theorem projection_differentiable (hx : x ∈ a.chart.source) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, B) f x := by
  apply (mdifferentiableAt_snd.comp x (a.holChart x hx)).congr_of_eventuallyEq
  filter_upwards [a.chart.open_source.mem_nhds hx] with y hy
  exact (a.adapted y hy).symm

/-- The complex derivative of the adapted chart, with inverse given by the
derivative of its inverse chart. -/
def tangentFrame (hx : x ∈ a.chart.source) :
    TangentSpace 𝓘(ℂ, E) x ≃L[ℂ] (V × TangentSpace 𝓘(ℂ, B) (f x)) :=
  let h : a.chart.MDifferentiable 𝓘(ℂ, E) (𝓘(ℂ, V).prod 𝓘(ℂ, B)) :=
    ⟨fun y hy => (a.holChart y hy).mdifferentiableWithinAt,
      fun z hz => (a.holInverse z hz).mdifferentiableWithinAt⟩
  h.mfderiv hx

/-- In the chart tangent frame, the second coordinate is exactly df. -/
theorem tangentFrame_snd (hx : x ∈ a.chart.source) (w : TangentSpace 𝓘(ℂ, E) x) :
    (a.tangentFrame hx w).2 = projection (E := E) (B := B) f x w := by
  have germ : Prod.snd ∘ a.chart =ᶠ[𝓝 x] f := by
    filter_upwards [a.chart.open_source.mem_nhds hx] with y hy
    exact a.adapted y hy
  have h := germ.mfderiv_eq (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, B))
  rw [mfderiv_comp x mdifferentiableAt_snd (a.holChart x hx), mfderiv_snd] at h
  exact congrArg (fun L : E →L[ℂ] B => L w) h

/-- Restrict the actual chart differential to the vertical tangent,
identifying the kernel of df with the fiber coordinate space. -/
def verticalFrame (hx : x ∈ a.chart.source) :
    Vertical (E := E) (B := B) f x ≃ₗ[ℂ] V := by
  let e := a.tangentFrame hx
  let lift (v : V) : Vertical (E := E) (B := B) f x :=
    ⟨e.symm (v,0),by
      change projection (E := E) (B := B) f x (e.symm (v,0)) = 0
      rw [← a.tangentFrame_snd hx]
      exact congrArg Prod.snd (e.apply_symm_apply (v,0))⟩
  refine
    { toFun := fun z => (e z.val).1
      map_add' := ?_
      map_smul' := ?_
      invFun := lift
      left_inv := ?_
      right_inv := ?_ }
  · intro z z'
    change (e (z.val + z'.val)).1 = (e z.val).1 + (e z'.val).1
    rw [map_add]
    rfl
  · intro c z
    change (e (c • z.val)).1 = c • (e z.val).1
    rw [map_smul]
    rfl
  · intro z
    apply Subtype.ext
    change e.symm ((e z.val).1,0) = z.val
    have hz : (e z.val).2 = 0 := (a.tangentFrame_snd hx _).trans z.property
    have he : ((e z.val).1, 0) = e z.val := Prod.ext rfl hz.symm
    rw [he, e.symm_apply_apply]
  · intro v
    exact congrArg Prod.fst (e.apply_symm_apply (v,0))

/-- Hold the fiber coordinate fixed and vary the base point in the inverse chart. -/
def localSection (hx : x ∈ a.chart.source) : LocalSectionAt (E := E) (B := B) f x := by
  let i : S → V × S := fun s => ((a.chart x).1, s)
  have hix : i (f x) = a.chart x := Prod.ext rfl (a.adapted x hx).symm
  have continuous_i : Continuous i := continuous_const.prodMk continuous_id
  have inTarget : ∀ᶠ s in 𝓝 (f x), i s ∈ a.chart.target :=
    continuous_i.continuousAt (a.chart.open_target.mem_nhds (by rw [hix]; exact a.chart.map_source hx))
  refine ⟨a.chart.symm ∘ i, ?_, ?_, ?_⟩
  · change a.chart.symm (i (f x)) = x
    rw [hix, a.chart.left_inv hx]
  · exact ((hix.symm ▸ a.holInverse _ (a.chart.map_source hx))).comp (f x)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  · filter_upwards [inTarget] with s hs
    change f (a.chart.symm (i s)) = s
    rw [← a.adapted _ (a.chart.map_target hs), a.chart.right_inv hs]

/-- The standard horizontal splitting σ_a in the paper. -/
def sigma (hx : x ∈ a.chart.source) : HorizontalLift (E := E) (B := B) f x :=
  splittingOfLocalSection (a.localSection hx) (a.projection_differentiable hx)

/-- In the adapted chart, the derivative of the horizontal lift has
zero vertical coordinate and the original base vector as second coordinate. -/
theorem sigma_coordinates (hx : x ∈ a.chart.source) (v : TangentSpace 𝓘(ℂ, B) (f x)) :
    mfderiv 𝓘(ℂ, E) (𝓘(ℂ, V).prod 𝓘(ℂ, B)) a.chart x ((a.sigma hx).val v) = (0, v) := by
  let i : S → V × S := fun s => ((a.chart x).1, s)
  have hix : i (f x) = a.chart x := Prod.ext rfl (a.adapted x hx).symm
  have continuous_i : Continuous i := continuous_const.prodMk continuous_id
  have inTarget : ∀ᶠ s in 𝓝 (f x), i s ∈ a.chart.target :=
    continuous_i.continuousAt (a.chart.open_target.mem_nhds (by rw [hix]; exact a.chart.map_source hx))
  have inChart : a.chart ∘ (a.localSection hx).lift =ᶠ[𝓝 (f x)] (fun s => ((a.chart x).1, s)) := by
    filter_upwards [inTarget] with s hs
    exact a.chart.right_inv hs
  have hd := inChart.mfderiv_eq (I := 𝓘(ℂ, B)) (I' := 𝓘(ℂ, V).prod 𝓘(ℂ, B))
  change mfderiv 𝓘(ℂ, E) (𝓘(ℂ, V).prod 𝓘(ℂ, B)) a.chart x
    (mfderiv 𝓘(ℂ, B) 𝓘(ℂ, E) (a.localSection hx).lift (f x) v) = (0, v)
  rw [← mfderiv_comp_apply_of_eq (f x) (a.holChart x hx)
      (a.localSection hx).differentiable (a.localSection hx).through, hd, mfderiv_prod_right]
  rfl

theorem projection_surjective (hx : x ∈ a.chart.source) :
    Function.Surjective (projection (E := E) (B := B) f x) :=
  fun v => ⟨(a.sigma hx).val v, (a.sigma hx).property v⟩

/-- Exactness at TX: the vertical inclusion has image ker df. -/
theorem range_vertical_inclusion :
    LinearMap.range (Vertical (E := E) (B := B) f x).subtype =
      LinearMap.ker (projection (E := E) (B := B) f x) := Submodule.range_subtype _

end AdaptedChart

/-- A chosen adapted holomorphic atlas as used in the Čech representative. -/
structure AdaptedAtlas (f : X → S) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ι : Type*) where
  atChart : ι → AdaptedChart (E := E) (B := B) f V
  covers : ∀ x, ∃ i, x ∈ (atChart i).chart.source

namespace AdaptedAtlas

variable {ι : Type*} (atlas : AdaptedAtlas (E := E) (B := B) f V ι)

def sigma (i : ι) (x : X) (hx : x ∈ (atlas.atChart i).chart.source) :
    HorizontalLift (E := E) (B := B) f x := (atlas.atChart i).sigma hx

include atlas in
theorem surjective (x : X) : Function.Surjective (projection (E := E) (B := B) f x) := by
  obtain ⟨i, hi⟩ := atlas.covers x
  exact (atlas.atChart i).projection_surjective hi

end AdaptedAtlas

end NonlinearHodge.PaperGeometry.TangentSequence
