import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasHomTransitions

/-! # Independence of holomorphic tangent sections from the adapted atlas -/

noncomputable section
open TopologicalSpace CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault HolomorphicFrames

universe u
variable {X S E B V ι κ : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} {W : OpenCover X κ}

/-- The two original covers, with all their original coordinates, considered
together. This also creates the mixed overlaps required for comparison. -/
def joinedCover (U : OpenCover X ι) (W : OpenCover X κ) : OpenCover X (ι ⊕ κ) where
  U := Sum.elim U.U W.U
  covers x := by obtain ⟨i, hi⟩ := U.covers x; exact ⟨.inl i, hi⟩

variable (k : Atlas (E := E) (B := B) f U V) (l : Atlas (E := E) (B := B) f W V)

def joinedAtlas : Atlas (E := E) (B := B) f (joinedCover U W) V where
  chart := Sum.elim k.chart l.chart
  base := Sum.elim k.base l.base
  source i := by cases i with | inl i => exact k.source i | inr j => exact l.source j
  inBase i := by cases i with | inl i => exact k.inBase i | inr j => exact l.inBase j
  adapted i := by cases i with | inl i => exact k.adapted i | inr j => exact l.adapted j
  holomorphic := k.holomorphic
  totalD i := by cases i with | inl i => exact k.totalD i | inr j => exact l.totalD j
  baseD i := by cases i with | inl i => exact k.baseD i | inr j => exact l.baseD j
  total_derivative i := by cases i with | inl i => exact k.total_derivative i | inr j => exact l.total_derivative j
  base_derivative i := by cases i with | inl i => exact k.base_derivative i | inr j => exact l.base_derivative j

theorem joined_inverseHolomorphic (hk : k.InverseHolomorphic) (hl : l.InverseHolomorphic) :
    (k.joinedAtlas l).InverseHolomorphic := by
  intro j
  cases j with | inl i => exact hk i | inr i => exact hl i

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]

private theorem mdifferentiable_baseChange (hk : k.InverseHolomorphic)
    (i j : ι) (x : U.U i) (hx : x.val ∈ U.U j) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B →L[ℂ] B) (k.baseChange i j) x.val := by
  let L := (ContinuousLinearMap.compL ℂ B (B × V) B (ContinuousLinearMap.fst ℂ B V)).comp
    ((ContinuousLinearMap.compL ℂ B (B × V) (B × V)).flip (ContinuousLinearMap.inl ℂ B V))
  exact (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt).comp _
    (k.mdifferentiableAt_totalChange hk i j x hx)

private theorem mdiff_compMatrix {T₁ T₂ T₃ : Type*}
    [NormedAddCommGroup T₁] [NormedSpace ℂ T₁]
    [NormedAddCommGroup T₂] [NormedSpace ℂ T₂]
    [NormedAddCommGroup T₃] [NormedSpace ℂ T₃]
    {A : X → (T₂ →L[ℂ] T₃)} {D : X → (T₁ →L[ℂ] T₂)} {x : X}
    (hA : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,T₂ →L[ℂ] T₃) A x)
    (hD : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,T₁ →L[ℂ] T₂) D x) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,T₁ →L[ℂ] T₃) (fun y => (A y).comp (D y)) x := by
  have hb : IsBoundedBilinearMap ℂ (fun p : (T₂ →L[ℂ] T₃) × (T₁ →L[ℂ] T₂) => p.1.comp p.2) :=
    isBoundedBilinearMap_comp
  have pair : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,(T₂ →L[ℂ] T₃) × (T₁ →L[ℂ] T₂))
      (fun y => (A y, D y)) x := (mdifferentiableAt_prod_module_iff _).2 ⟨hA, hD⟩
  exact (mdifferentiableAt_iff_differentiableAt.mpr (hb.differentiableAt _)).comp x pair

/-- A holomorphic Hom section on the first cover is holomorphic on the
second. Its germ is transformed by the actual mixed transition Jacobians
on the joined cover. -/
theorem regular_tangentHom_of_atlas (hk : k.InverseHolomorphic) (hl : l.InverseHolomorphic)
    {O : Opens X} {a : (x : O) → SplittingCochains.Ambient (E := E) (B := B) f x.val}
    (h : Regular (E := E) (homFrames k.baseFrame k.totalFrame) a) :
    Regular (E := E) (homFrames l.baseFrame l.totalFrame) a := by
  intro x j hx
  obtain ⟨i, hi⟩ := U.covers x.val
  obtain ⟨g, hg, D, hxD, hO, hI, eq⟩ := h x i hi
  let K := k.joinedAtlas l
  let I : ι ⊕ κ := .inl i
  let J : ι ⊕ κ := .inr j
  have inv := k.joined_inverseHolomorphic l hk hl
  let T := K.totalChange I J
  let R := K.baseChange J I
  have hT := K.mdifferentiableAt_totalChange inv I J ⟨x.val, hi⟩ hx
  have hR := mdifferentiable_baseChange K inv J I ⟨x.val, hx⟩ hi
  refine ⟨fun y => (T y).comp ((g y).comp (R y)), mdiff_compMatrix hT (mdiff_compMatrix hg hR),
    D ⊓ W.U j, ⟨hxD,hx⟩, inf_le_left.trans hO, inf_le_right, ?_⟩
  intro y
  let yi : (joinedCover U W).U I := ⟨y.val, hI y.property.1⟩
  let yj : (joinedCover U W).U J := ⟨y.val, y.property.2⟩
  have ht := K.totalChange_eq inv I J yi yj.property
  have hr := K.baseChange_eq inv J I yj yi.property
  change (K.totalChange I J y.val).comp ((g y.val).comp (K.baseChange J I y.val)) = _
  rw [ht, hr, eq ⟨y.val, y.property.1⟩]
  apply ContinuousLinearMap.ext
  intro w
  change l.totalD j _ ((k.totalD i _).symm (k.totalD i _
    (a _ ((k.baseD i _).symm (k.baseD i _ ((l.baseD j _).symm w)))))) = _
  erw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The analogous assertion for the sheaf of endomorphisms of the
pullback tangent of the base. -/
theorem regular_baseEnd_of_atlas (hk : k.InverseHolomorphic) (hl : l.InverseHolomorphic)
    {O : Opens X} {a : (x : O) → TangentSpace 𝓘(ℂ,B) (f x.val) →ₗ[ℂ] TangentSpace 𝓘(ℂ,B) (f x.val)}
    (h : Regular (E := E) (homFrames k.baseFrame k.baseFrame) a) :
    Regular (E := E) (homFrames l.baseFrame l.baseFrame) a := by
  intro x j hx
  obtain ⟨i, hi⟩ := U.covers x.val
  obtain ⟨g, hg, D, hxD, hO, hI, eq⟩ := h x i hi
  let K := k.joinedAtlas l
  let I : ι ⊕ κ := .inl i
  let J : ι ⊕ κ := .inr j
  have inv := k.joined_inverseHolomorphic l hk hl
  let T := K.baseChange I J
  let R := K.baseChange J I
  have hT := mdifferentiable_baseChange K inv I J ⟨x.val, hi⟩ hx
  have hR := mdifferentiable_baseChange K inv J I ⟨x.val, hx⟩ hi
  refine ⟨fun y => (T y).comp ((g y).comp (R y)), mdiff_compMatrix hT (mdiff_compMatrix hg hR),
    D ⊓ W.U j, ⟨hxD,hx⟩, inf_le_left.trans hO, inf_le_right, ?_⟩
  intro y
  let yi : (joinedCover U W).U I := ⟨y.val, hI y.property.1⟩
  let yj : (joinedCover U W).U J := ⟨y.val, y.property.2⟩
  have ht := K.baseChange_eq inv I J yi yj.property
  have hr := K.baseChange_eq inv J I yj yi.property
  change (K.baseChange I J y.val).comp ((g y.val).comp (K.baseChange J I y.val)) = _
  rw [ht, hr, eq ⟨y.val, y.property.1⟩]
  apply ContinuousLinearMap.ext
  intro w
  change l.baseD j _ ((k.baseD i _).symm (k.baseD i _
    (a _ ((k.baseD i _).symm (k.baseD i _ ((l.baseD j _).symm w)))))) = _
  erw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
