import ComplexFiberBundle.Geometry.HodgeVariation.HiggsClassSquare

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} {i k : κ} {x : S}

omit [Group G] [TopologicalSpace G] in
theorem FrameGerm.reparam (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
    (hs : FrameGerm A (j.e k) u σ (j.e k x) a) :
    FrameGerm A (j.e i) u (σ ∘ (j.e k ∘ (j.e i).symm)) (j.e i x)
      (j.jac i k x • a) := by
  let g := j.e k ∘ (j.e i).symm
  let y := j.e i x
  have gy : g y = j.e k x := congrArg (j.e k) ((j.e i).left_inv hi)
  have hg : DifferentiableAt ℂ g y := j.compatible i k x hi hk
  have hd : HasFDerivAt g ((fderiv ℂ g y).restrictScalars ℝ) y :=
    hg.hasFDerivAt.restrictScalars ℝ
  have hin : y ∈ (j.e i).target := (j.e i).map_source hi
  have hs' : FrameGerm A (j.e k) u σ (g y) a := gy.symm ▸ hs
  have hc := hs'.1.2.2.1.comp hg.continuousAt
  have hp : A.π ∘ (σ ∘ g) =ᶠ[𝓝 y] (j.e i).symm := by
    have hnear : ∀ᶠ w in 𝓝 y, (j.e i).symm w ∈ (j.e k).source :=
      ((j.e i).symm.continuousAt hin).eventually ((j.e k).open_source.mem_nhds
        (by rw [show (j.e i).symm y = x from (j.e i).left_inv hi]; exact hk))
    filter_upwards [hnear,hg.continuousAt.eventually hs'.2] with w hw hπ
    exact hπ.trans ((j.e k).left_inv hw)
  refine ⟨⟨hin,hp.self_of_nhds,hc,?_⟩,hp⟩
  intro l hl
  let t := A.c l ∘ σ
  obtain ⟨ht,hφ⟩ := hs'.1.2.2.2 l hl
  have hcomp := ht.hasFDerivAt.comp y hd
  have he (w : ℂ) : ((fderiv ℂ g y).restrictScalars ℝ) w = w * j.jac i k x := by
    change fderiv ℂ g y w = w * fderiv ℂ g y 1
    simpa only [smul_eq_mul,mul_one] using (fderiv ℂ g y).map_smul w (1 : ℂ)
  refine ⟨hcomp.differentiableAt,?_⟩
  intro w
  change fderiv ℝ (t ∘ g) y (Complex.I*w) =
      u.J l (t (g y)) (fderiv ℝ (t ∘ g) y w) ∧
    u.Φ l (t (g y)) (fderiv ℝ (t ∘ g) y w) = w • j.jac i k x • a
  rw [hcomp.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    he,he,mul_assoc,← mul_smul]
  exact hφ _

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

open Classical in
def squareTable (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) (k : κ) (z : ℂ) : ℂ :=
  if hz : z ∈ (j.e k).target then fiberSquare pr hc hz w else 0

omit [FiniteDimensional ℂ Z] in
theorem squareTable_eq (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) (hz : z ∈ (j.e k).target) :
    squareTable (j := j) pr hc w k z = fiberSquare pr hc hz w := by
  simp [squareTable,hz]

theorem squareTable_hol (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) (k : κ) (z : ℂ) (hz : z ∈ (j.e k).target) :
    DifferentiableAt ℂ (squareTable (j := j) pr hc w k) z := by
  obtain ⟨r,hr,f,hf⟩ := w.property
  let o : (Parameter.affine 0).Pts := ⟨0,Set.mem_univ _⟩
  let p : Loc (Parameter.affine 0) := (z,o)
  have hp : p ∈ f.domain k p := (hf.1 k p).2 hz
  obtain ⟨g,hd,he⟩ := (hf.2.1 k p p hp).2
  let m : ℂ → Z := fun y => g (y,o.val)
  have hm : DifferentiableAt ℂ m z := by
    have dy : DifferentiableAt ℂ (fun y : ℂ => (y,o.val)) z :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact hd.self_of_nhds.comp z dy
  apply (chartKilling_diff hc hm).congr_of_eventuallyEq
  have hy : ContinuousAt (fun y : ℂ => (y,o)) z := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hy.eventually he,hy.eventually ((hf.1 k p).1.mem_nhds hp)] with y he' hy'
  have hs := frameGerm_of_family (r := r) hf p o hy'
  have hq := fiberSquare_from_frame pr hc hs.1.1 w (r o) (hr o) hs
  exact ((squareTable_eq (j := j) pr hc w hs.1.1).trans hq).trans
    (congrArg (fun v => hc.chartKilling v v) he')

omit [FiniteDimensional ℂ Z] in
theorem squareTable_glue (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) (i k : κ) (x : S)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    squareTable (j := j) pr hc w i (j.e i x) =
      (j.jac i k x)^2 * squareTable (j := j) pr hc w k (j.e k x) := by
  obtain ⟨r,hr,f,hf⟩ := w.property
  let o : (Parameter.affine 0).Pts := ⟨0,Set.mem_univ _⟩
  let p : Loc (Parameter.affine 0) := (j.e k x,o)
  have hs := frameGerm_of_family (r := r) hf p o ((hf.1 k p).2 ((j.e k).map_source hk))
  have ht := hs.reparam (j := j) hi hk
  rw [squareTable_eq (j := j) pr hc w hs.1.1,squareTable_eq (j := j) pr hc w ht.1.1,
    fiberSquare_from_frame pr hc _ w (r o) (hr o) hs,
    fiberSquare_from_frame pr hc _ w (r o) (hr o) ht]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sq,mul_assoc]

def fiberQuadratic (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) : quadratic j :=
  ⟨squareTable (j := j) pr hc w,
    fun i z hz => by simp [squareTable,hz],
    squareTable_hol (j := j) pr hc w, squareTable_glue (j := j) pr hc w⟩

theorem fiberQuadratic_frame (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e)
    (r : Subtype (stablePair A j.e H e F)) (hr : Quot.mk _ r = w.val)
    (hs : FrameGerm A (j.e k) r.val σ z a) :
    (fiberQuadratic (j := j) pr hc w).val k z = hc.chartKilling a a :=
  (squareTable_eq (j := j) pr hc w hs.1.1).trans
    (fiberSquare_from_frame pr hc hs.1.1 w r hr hs)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
