import NonlinearBKNMorphism.Algebra.LieTheory.LieHomRegularity
import Mathlib.Analysis.Calculus.MeanValue

/-!
Li–Sheng, Associated bundles, Definition 2.34. A local homomorphism is
determined near the identity by its differential. We apply this both to
the restriction of the local complex integral and to the uniqueness of
holomorphic extensions. All differentials are in identity charts.
-/

noncomputable section

open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration

namespace ComplexFiberBundle.Algebra.LieGroups.CentralExtension

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

private theorem flatNear {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {a : X}
    (h : ∀ᶠ x in 𝓝 a, HasFDerivAt f (0 : X →L[ℝ] F) x) :
    ∀ᶠ x in 𝓝 a, f x = f a := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (show {x | HasFDerivAt f (0 : X →L[ℝ] F) x} ∈ 𝓝 a from h)
  have d (x : X) (hx : x ∈ Metric.ball a r) : HasFDerivAt f (0 : X →L[ℝ] F) x := hs hx
  filter_upwards [Metric.ball_mem_nhds a hr] with x hx
  have b := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le
    (f := f) (C := 0) (fun y hy => (d y hy).differentiableAt)
    (fun y hy => by simp [(d y hy).fderiv]) (Metric.mem_ball_self hr) hx
  rw [zero_mul] at b
  have e := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm b (norm_nonneg _)))
  first | exact e | exact e.symm

private def actionCoords (F H : Type*) [TopologicalSpace F] [Group H]
    [TopologicalSpace H] [ChartedSpace F H] (p : (F × F) × F) : F :=
  let k := chartAt F (1 : H)
  k (k.symm p.1.1 * k.symm p.2 * (k.symm p.1.2)⁻¹)

private theorem actionDiff (F H : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℂ,F) ∞ H] :
    ∀ᶠ p in 𝓝 ((unitPoint F H,unitPoint F H),unitPoint F H),
      DifferentiableAt ℝ (actionCoords F H) p := by
  let I := 𝓘(ℂ,F)
  let J := (I.prod I).prod I
  let m := fun p : (H × H) × H => p.1.1 * p.2 * p.1.2⁻¹
  have hp : ContMDiff J (I.prod I) ∞ (fun p : (H × H) × H => p.1) := contMDiff_fst
  have hq : ContMDiff J I ∞ (fun p : (H × H) × H => p.2) := contMDiff_snd
  have hl : ContMDiff (I.prod I) I ∞ (fun p : H × H => p.1) := contMDiff_fst
  have hr : ContMDiff (I.prod I) I ∞ (fun p : H × H => p.2) := contMDiff_snd
  have hm : ContMDiff J I ∞ m := ((hl.comp hp).mul hq).mul (hr.comp hp).inv
  have h := hm (((1 : H),1),1)
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)
  let k := chartAt F (1 : H)
  change ContDiffAt ℂ ∞ (fun z : (F × F) × F => chartAt F (m ((1,1),1))
    (m ((k.symm z.1.1,k.symm z.1.2),k.symm z.2)))
    ((unitPoint F H,unitPoint F H),unitPoint F H) at d
  rw [show m ((1,1),1) = 1 by simp [m]] at d
  have da : ContDiffAt ℂ ∞ (actionCoords F H)
      ((unitPoint F H,unitPoint F H),unitPoint F H) := d
  filter_upwards [diffNear da] with z hz
  exact (hz.hasFDerivAt.restrictScalars ℝ).differentiableAt

private theorem diagonalZero {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : X) (b : F) (A : (F × F) × F → F) (u v : X → F)
    (hu : u a = b) (hv : v a = b) (D : X →L[ℝ] F)
    (du : HasFDerivAt u D a) (dv : HasFDerivAt v D a)
    (dA : DifferentiableAt ℝ A ((b,b),b))
    (diag : ∀ᶠ y in 𝓝 a, A ((u y,u y),b) = b) :
    HasFDerivAt (fun y => A ((u y,v y),b)) (0 : X →L[ℝ] F) a := by
  let T := fderiv ℝ A ((b,b),b)
  have h₁ : HasFDerivAt A T ((u a,u a),b) := by rw [hu]; exact dA.hasFDerivAt
  have h₂ : HasFDerivAt A T ((u a,v a),b) := by rw [hu,hv]; exact dA.hasFDerivAt
  have dc : HasFDerivAt (fun _ : X => b) (0 : X →L[ℝ] F) a := by
    apply hasFDerivAt_const
  have d₁ := h₁.comp a ((du.prodMk du).prodMk dc)
  have d₂ := h₂.comp a ((du.prodMk dv).prodMk dc)
  have d₃ : HasFDerivAt (fun _ : X => b)
      (T.comp ((D.prod D).prod (0 : X →L[ℝ] F))) a := by
    refine d₁.congr_of_eventuallyEq ?_
    filter_upwards [diag] with y hy
    exact hy.symm
  rw [d₃.unique dc] at d₂
  exact d₂

private theorem applyZero {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (F × F) × F → F) (p : F × F) (b : F)
    (d : DifferentiableAt ℝ A (p,b)) (r : X → F) (x : X)
    (e : r x = b) (h : HasFDerivAt r (0 : X →L[ℝ] F) x) :
    HasFDerivAt (fun y => A (p,r y)) (0 : X →L[ℝ] F) x := by
  have d' : DifferentiableAt ℝ A (p,r x) := by rw [e]; exact d
  have c : DifferentiableAt ℝ (fun _ : F => p) (r x) := by apply differentiableAt_const
  have k : DifferentiableAt ℝ (fun z => A (p,z)) (r x) :=
    d'.comp (r x) (c.prodMk differentiableAt_id)
  simpa [Function.comp_def] using k.hasFDerivAt.comp x h

/-- The quotient of two local homomorphisms with the same derivative has
zero derivative at the identity. Translating the identity gives zero
derivative throughout a neighborhood, hence local equality. -/
private theorem equalUnits (X F : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace X G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [ChartedSpace F H] [LieGroup 𝓘(ℂ,F) ∞ H]
    (hs : ∀ᶠ p in 𝓝 (unitPoint X G,unitPoint X G),
      DifferentiableAt ℝ (shiftCoordinates X (1 : G)) p)
    (f g : G → H) (cf : ContinuousAt f 1) (cg : ContinuousAt g 1)
    (f1 : f 1 = 1) (g1 : g 1 = 1) (D : X →L[ℝ] F)
    (df : HasFDerivAt (unitExpression X F f) D (unitPoint X G))
    (dg : HasFDerivAt (unitExpression X F g) D (unitPoint X G))
    (mf : ∀ᶠ x in 𝓝 (1 : G), ∀ᶠ y in 𝓝 (1 : G), f (x*y) = f x * f y)
    (mg : ∀ᶠ x in 𝓝 (1 : G), ∀ᶠ y in 𝓝 (1 : G), g (x*y) = g x * g y) :
    f =ᶠ[𝓝 (1 : G)] g := by
  let e := chartAt X (1 : G)
  let k := chartAt F (1 : H)
  let a := e 1
  let b := k 1
  let u := unitExpression X F f
  let v := unitExpression X F g
  let A := actionCoords F H
  let δ := fun z => k (f (e.symm z) * (g (e.symm z))⁻¹)
  have he : (1 : G) ∈ e.source := mem_chart_source X _
  have hk : (1 : H) ∈ k.source := mem_chart_source F _
  have ea : e.symm a = 1 := e.left_inv he
  have kb : k.symm b = 1 := k.left_inv hk
  have te : Tendsto e.symm (𝓝 a) (𝓝 (1 : G)) := backAt e he
  have tf : Tendsto (fun y => f (e.symm y)) (𝓝 a) (𝓝 (1 : H)) :=
    (tendValue cf f1).comp te
  have tg : Tendsto (fun y => g (e.symm y)) (𝓝 a) (𝓝 (1 : H)) :=
    (tendValue cg g1).comp te
  have su : ∀ᶠ y in 𝓝 a, f (e.symm y) ∈ k.source := tf (k.open_source.mem_nhds hk)
  have sv : ∀ᶠ y in 𝓝 a, g (e.symm y) ∈ k.source := tg (k.open_source.mem_nhds hk)
  have ua : u a = b := by
    change k (f (e.symm a)) = k 1
    rw [ea,f1]
  have va : v a = b := by
    change k (g (e.symm a)) = k 1
    rw [ea,g1]
  have ac : ∀ᶠ p in 𝓝 ((b,b),b), DifferentiableAt ℝ A p := actionDiff F H
  have dia : ∀ᶠ y in 𝓝 a, A ((u y,u y),b) = b := by
    filter_upwards [su] with y hy
    change k (k.symm (k (f (e.symm y))) * k.symm b *
      (k.symm (k (f (e.symm y))))⁻¹) = k 1
    rw [k.left_inv hy,kb,mul_one,mul_inv_cancel]
  have ds := diagonalZero a b A u v ua va D df dg ac.self_of_nhds dia
  have d0 : HasFDerivAt δ (0 : X →L[ℝ] F) a := by
    refine ds.congr_of_eventuallyEq ?_
    filter_upwards [su,sv] with y hy hy'
    change k (f (e.symm y) * (g (e.symm y))⁻¹) =
      k (k.symm (k (f (e.symm y))) * k.symm b * (k.symm (k (g (e.symm y))))⁻¹)
    rw [k.left_inv hy,k.left_inv hy',kb,mul_one]
  have da : δ a = b := by
    change k (f (e.symm a) * (g (e.symm a))⁻¹) = k 1
    rw [ea,f1,g1,inv_one,one_mul]
  have tq : Tendsto (fun y => f y * (g y)⁻¹) (𝓝 (1 : G)) (𝓝 (1 : H)) :=
    tendValue (cf.mul cg.inv) (by rw [f1,g1,inv_one,one_mul])
  have sq : ∀ᶠ y in 𝓝 (1 : G), f y * (g y)⁻¹ ∈ k.source :=
    tq (k.open_source.mem_nhds hk)
  have cd : Continuous (fun z : X => (z,z)) := continuous_id.prodMk continuous_id
  have ca : ContinuousAt (fun z => ((u z,v z),b)) a :=
    (df.continuousAt.prodMk dg.continuousAt).prodMk continuousAt_const
  have ta : Tendsto (fun z => ((u z,v z),b)) (𝓝 a) (𝓝 ((b,b),b)) :=
    tendValue ca (by rw [ua,va])
  have dz : ∀ᶠ x in 𝓝 a, HasFDerivAt δ (0 : X →L[ℝ] F) x := by
    filter_upwards [(cd.tendsto a).eventually hs,ta.eventually ac,su,sv,
      e.open_target.mem_nhds (e.map_source he),te.eventually mf,te.eventually mg]
      with x hx hax hfu hgv xt fx gx
    let t := e.symm x
    let r := fun y => t⁻¹ * e.symm y
    let S := fun y => e (r y)
    have rx : r x = 1 := inv_mul_cancel t
    have tr : Tendsto r (𝓝 x) (𝓝 (1 : G)) :=
      tendValue (continuousAt_const.mul (e.symm.continuousAt xt)) rx
    have sx : S x = a := congrArg e rx
    have c : DifferentiableAt ℝ (fun _ : X => x) x := by apply differentiableAt_const
    have sd : DifferentiableAt ℝ S x := hx.comp x (c.prodMk differentiableAt_id)
    have d' : HasFDerivAt δ (0 : X →L[ℝ] F) (S x) := by rw [sx]; exact d0
    have zz : HasFDerivAt (fun y => δ (S y)) (0 : X →L[ℝ] F) x := by
      simpa [Function.comp_def] using d'.comp x sd.hasFDerivAt
    have val : δ (S x) = b := by rw [sx,da]
    refine (applyZero A (u x,v x) b hax (fun y => δ (S y)) x val zz).congr_of_eventuallyEq ?_
    filter_upwards [tr (e.open_source.mem_nhds he),tr.eventually sq,
      tr.eventually fx,tr.eventually gx] with y hry hy hfy hgy
    change r y ∈ e.source at hry
    change f (r y) * (g (r y))⁻¹ ∈ k.source at hy
    change f t ∈ k.source at hfu
    change g t ∈ k.source at hgv
    have ef : f (e.symm y) = f t * f (r y) :=
      (congrArg f (mul_inv_cancel_left t (e.symm y))).symm.trans hfy
    have eg : g (e.symm y) = g t * g (r y) :=
      (congrArg g (mul_inv_cancel_left t (e.symm y))).symm.trans hgy
    change k (f (e.symm y) * (g (e.symm y))⁻¹) = k (k.symm (k (f t)) *
      k.symm (k (f (e.symm (e (r y))) * (g (e.symm (e (r y))))⁻¹)) *
      (k.symm (k (g t)))⁻¹)
    rw [e.left_inv hry,k.left_inv hy,k.left_inv hfu,k.left_inv hgv,ef,eg,mul_inv_rev]
    simp only [mul_assoc]
  have tc : Tendsto e (𝓝 (1 : G)) (𝓝 a) := e.continuousAt he
  filter_upwards [tc.eventually (flatNear dz),e.open_source.mem_nhds he,sq] with y hy ys yq
  have eq := hy.trans da
  change k (f (e.symm (e y)) * (g (e.symm (e y)))⁻¹) = k 1 at eq
  rw [e.left_inv ys] at eq
  have eq' := congrArg k.symm eq
  rw [k.left_inv yq,k.left_inv hk] at eq'
  calc
    f y = f y * (g y)⁻¹ * g y := by rw [mul_assoc,inv_mul_cancel,mul_one]
    _ = g y := by rw [eq',one_mul]

section RealForm

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {P H : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [SecondCountableTopology P] [ChartedSpace E P]
  [IsManifold 𝓘(ℂ,E) ∞ P] [LieGroup 𝓘(ℂ,E) ∞ P]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [SecondCountableTopology H] [ChartedSpace F H]
  [IsManifold 𝓘(ℂ,F) ∞ H] [LieGroup 𝓘(ℂ,F) ∞ H]

theorem localExtension (L : Subgroup P) [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace X L] [IsManifold 𝓘(ℝ,X) ∞ L] [LieGroup 𝓘(ℝ,X) ∞ L]
    (hL : (L : Set P) ⊆ connectedComponent (1 : P))
    (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype)
    (hs : Function.Bijective (fun z : X × X => differential X E L.subtype z.1 +
      Complex.I • differential X E L.subtype z.2))
    (f : L →* H) (hf : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ f) :
    ∃ (U : Set P) (b : P → H), IsOpen U ∧ 1 ∈ U ∧
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b 1 ∧ b 1 = 1 ∧
      (∀ x y, x ∈ U → y ∈ U → x*y ∈ U → b (x*y) = b x * b y) ∧
      ∀ᶠ x in 𝓝 (1 : L), b (L.subtype x) = f x := by
  obtain ⟨⟨A,⟨hA,ha⟩,_⟩,_⟩ :=
    NzLean.Algebra.RealFormDifferentialExtension.extendDifferential
      (X := X) (E := E) (F := F) L hL hj hs f hf
  have br : ∀ u v, A (leftBracket (chartAt E (1 : P)) u v) =
      leftBracket (chartAt F (1 : H)) (A u) (A v) := by
    intro u v
    rw [frameBracket_eq_adjointBracket E P,frameBracket_eq_adjointBracket F H]
    exact hA u v
  obtain ⟨U,b,ho,hu,hb,hb1,db,hm⟩ :=
    NzLean.Algebra.LocalHolomorphicIntegration.exists_local_holomorphic_hom
      (S := P) (H := H) A br
  refine ⟨U,b,ho,hu,hb 1 hu,hb1,hm,?_⟩
  let B : E →L[ℂ] F := ⟨A,A.continuous_of_finiteDimensional⟩
  have db' : HasFDerivAt (unitExpression E F b) B (unitPoint E P) := db
  have dj : HasFDerivAt (unitExpression X E L.subtype)
      (differential X E L.subtype) (unitPoint X L) :=
    smoothUnitDerivative ℝ X E L.subtype hj (map_one L.subtype)
  have df : HasFDerivAt (unitExpression X F f) (differential X F f) (unitPoint X L) :=
    smoothUnitDerivative ℝ X F f hf (map_one f)
  have d := composeUnits hj.continuous.continuousAt (map_one L.subtype) dj
    (db'.restrictScalars ℝ)
  have eq : (B.restrictScalars ℝ).comp (differential X E L.subtype) = differential X F f := by
    apply ContinuousLinearMap.ext
    intro x
    exact ha x
  rw [eq] at d
  have cb : ContinuousAt b (L.subtype 1) := by
    rw [map_one]
    exact (hb 1 hu).continuousAt
  refine equalUnits X F (diffNear (shiftSmooth ℝ X (1 : L)))
    (fun x => b (L.subtype x)) f (cb.comp hj.continuous.continuousAt)
    hf.continuous.continuousAt (by rw [map_one,hb1]) (map_one f)
    (differential X F f) d df ?_
    (Eventually.of_forall fun x => Eventually.of_forall fun y => map_mul f x y)
  have tj : Tendsto (L.subtype : L → P) (𝓝 1) (𝓝 1) :=
    tendValue hj.continuous.continuousAt (map_one L.subtype)
  have pre : ∀ᶠ x in 𝓝 (1 : L), L.subtype x ∈ U := tj (ho.mem_nhds hu)
  filter_upwards [pre] with x hx
  have tx : Tendsto (fun y : L => L.subtype x * L.subtype y) (𝓝 1) (𝓝 (L.subtype x)) :=
    tendValue (continuousAt_const.mul hj.continuous.continuousAt) (by rw [map_one,mul_one])
  filter_upwards [pre,tx (ho.mem_nhds hx)] with y hy hxy
  rw [map_mul]
  exact hm _ _ hx hy hxy

theorem determinedNearUnit (L : Subgroup P) [ChartedSpace X L]
    (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype)
    (hs : Function.Bijective (fun z : X × X => differential X E L.subtype z.1 +
      Complex.I • differential X E L.subtype z.2))
    (g k : P →* H) (hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) g)
    (hk : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) k)
    (same : ∀ x : L, g (L.subtype x) = k (L.subtype x)) :
    (g : P → H) =ᶠ[𝓝 (1 : P)] (k : P → H) := by
  let A := fderiv ℂ (unitExpression E F g) (unitPoint E P)
  let B := fderiv ℂ (unitExpression E F k) (unitPoint E P)
  let J := differential X E L.subtype
  have da : HasFDerivAt (unitExpression E F g) A (unitPoint E P) := holUnitDerivative E F g hg
  have db : HasFDerivAt (unitExpression E F k) B (unitPoint E P) := holUnitDerivative E F k hk
  have dj : HasFDerivAt (unitExpression X E L.subtype) J (unitPoint X L) :=
    smoothUnitDerivative ℝ X E L.subtype hj (map_one L.subtype)
  have d₁ := composeUnits hj.continuous.continuousAt (map_one L.subtype) dj
    (da.restrictScalars ℝ)
  have d₂ := composeUnits hj.continuous.continuousAt (map_one L.subtype) dj
    (db.restrictScalars ℝ)
  have e : (fun x : L => g (L.subtype x)) = (fun x : L => k (L.subtype x)) := funext same
  rw [e] at d₁
  have hJ (x : X) : A (J x) = B (J x) := DFunLike.congr_fun (d₁.unique d₂) x
  have eq : A = B := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨⟨u,v⟩,hy⟩ := hs.surjective y
    change J u + Complex.I • J v = y at hy
    rw [← hy,map_add,map_add,map_smul,map_smul,hJ u,hJ v]
  rw [← eq] at db
  have sh : ∀ᶠ p in 𝓝 (unitPoint E P,unitPoint E P),
      DifferentiableAt ℝ (shiftCoordinates E (1 : P)) p := by
    filter_upwards [diffNear (shiftSmooth ℂ E (1 : P))] with p hp
    exact (hp.hasFDerivAt.restrictScalars ℝ).differentiableAt
  exact equalUnits E F sh g k (hg 1).continuousAt (hk 1).continuousAt
    (map_one g) (map_one k) (A.restrictScalars ℝ)
    (da.restrictScalars ℝ) (db.restrictScalars ℝ)
    (Eventually.of_forall fun x => Eventually.of_forall fun y => map_mul g x y)
    (Eventually.of_forall fun x => Eventually.of_forall fun y => map_mul k x y)

end RealForm

end ComplexFiberBundle.Algebra.LieGroups.CentralExtension

end
