import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantHadamardQuotient
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantRiemannianDistance
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanNormalCoordinates
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Filter Set Topology Manifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank (compactLie)
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.Ray
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent CartanGeometry Hadamard Hadamard.GeodesicallyComplete

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- Pass from a single positive form to Euclidean coordinates. The
temporary inner product here does not change the chart topology. -/
private lemma euclideanForm {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (B : U → U → ℝ)
    (hs : ∀ v w, B v w = B w v) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (ha : ∀ v w z, B (v+w) z = B v z + B w z)
    (hm : ∀ r : ℝ, ∀ v w, B (r • v) w = r * B v w) :
    ∃ e : U ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ U)),
      ∀ v, ‖e v‖ = Real.sqrt (B v v) := by
  let c : InnerProductSpace.Core ℝ U :=
    { inner := B
      conj_inner_symm := fun v w => by simpa using hs w v
      re_inner_nonneg := fun v => by
        change 0 ≤ B v v
        by_cases hv : v = 0
        · subst v
          exact le_of_eq (by simpa using (hm 0 0 0).symm)
        exact (hp _ hv).le
      add_left := ha
      smul_left := fun v w r => by simpa using hm r v w
      definite := fun v h => by
        by_contra hv
        exact (hp v hv).ne' h }
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := U)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ U)
  let e := (stdOrthonormalBasis ℝ U).repr
  refine ⟨e.toLinearEquiv, ?_⟩
  intro v
  exact (e.norm_map v).trans (norm_eq_sqrt_real_inner v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma quotientCoord
    (i : X →L[ℝ] E)
    (hsplit : Function.Bijective (fun z : X × X => i z.1 + Complex.I • i z.2))
    (j : X →ₗ[ℝ] V) (hj : Function.Bijective j) :
    ∃ q : E →L[ℝ] V, Function.Surjective q ∧
      (∀ x, q (i x) = 0) ∧ (∀ x, q (Complex.I • i x) = j x) ∧
      ∀ y, q y = 0 ↔ ∃ x, i x = y := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let S : X × X →ₗ[ℝ] E :=
    { toFun := fun z => i z.1 + Complex.I • i z.2
      map_add' := by intros; simp [smul_add]; abel
      map_smul' := by intros; simp [smul_add,smul_comm Complex.I] }
  let e := LinearEquiv.ofBijective S hsplit
  let q := (j.comp ((LinearMap.snd ℝ X X).comp e.symm.toLinearMap)).toContinuousLinearMap
  have h (u v : X) : q (i u + Complex.I • i v) = j v := by
    change j (e.symm (e (u,v))).2 = j v
    rw [e.symm_apply_apply]
  have h₁ (x : X) : q (i x) = 0 := by simpa using h x 0
  have h₂ (x : X) : q (Complex.I • i x) = j x := by simpa using h 0 x
  refine ⟨q,?_,h₁,h₂,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hj.surjective y
    exact ⟨_,h₂ x⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨⟨u,v⟩,rfl⟩ := hsplit.surjective y
      have hz : v = 0 := hj.injective (((h u v).symm.trans hy).trans (map_zero j).symm)
      exact ⟨u,by simp [hz]⟩
    · rintro ⟨x,rfl⟩
      exact h₁ x

omit [ConnectedSpace G] [FiniteDimensional ℂ E] in
/-- Once the radial formula holds on i k, invariance of its norm
under Ad(K) follows just from the left G-action on the quotient. -/
private lemma normAd_from_radial (c : ExpChart G E) (K : Subgroup G)
    (span : Spans c K) (q : E →L[ℝ] V)
    (ker : ∀ y, q y = 0 ↔ y ∈ c.realLie K)
    (d : G ⧸ K → G ⧸ K → ℝ)
    (inv : ∀ (g : G) (a b : G ⧸ K), d (g • a) (g • b) = d a b)
    (rad : ∀ X ∈ pSpace c K,
      d (QuotientGroup.mk (1 : G)) (QuotientGroup.mk (c.exp X)) = ‖q X‖)
    (k : G) (hk : k ∈ K) (w : E) : ‖q (c.Ad k w)‖ = ‖q w‖ := by
  have keeps (u : E) (hu : u ∈ c.realLie K) : c.Ad k u ∈ c.realLie K := by
    intro t
    rw [← Cartan.adScale, Cartan.expAd]
    exact K.mul_mem (K.mul_mem hk (hu t)) (K.inv_mem hk)
  obtain ⟨x,hx,y,hy,rfl⟩ := span w
  have fixed : k • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk 1 := by
    change (QuotientGroup.mk (k * 1) : G ⧸ K) = QuotientGroup.mk (1 : G)
    rw [mul_one]
    simpa using QuotientGroup.mk_mul_of_mem 1 hk
  have move : k • (QuotientGroup.mk (c.exp (Complex.I • y)) : G ⧸ K) =
      QuotientGroup.mk (c.exp (Complex.I • c.Ad k y)) := by
    rw [← map_smul,Cartan.expAd,QuotientGroup.mk_mul_of_mem _ (K.inv_mem hk)]
    rfl
  have h := inv k (QuotientGroup.mk 1) (QuotientGroup.mk (c.exp (Complex.I • y)))
  rw [fixed,move,rad _ ⟨_,keeps _ hy,rfl⟩,rad _ ⟨_,hy,rfl⟩] at h
  rw [map_add,map_add,map_add,(ker _).mpr hx,(ker _).mpr (keeps _ hx),zero_add,zero_add,map_smul]
  exact h

private lemma quotientDistance_axioms {W M : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace M] [T2Space M]
    [ChartedSpace W M] [IsManifold 𝓘(ℝ,W) ∞ M] [SimplyConnectedSpace M]
    {g : M → W →L[ℝ] W →L[ℝ] ℝ} (C : GeodesicallyComplete g) (hn : NPC g) :
    (∀ a b, distance g a b = distance g b a) ∧
    (∀ a b u, distance g a u ≤ distance g a b + distance g b u) := by
  let := metricENorm g
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,W) x) := metricSMul g
  have fin (a b : M) : riemannianEDist 𝓘(ℝ,W) a b ≠ ⊤ := by
    rw [C.radial_distance hn]
    exact ENNReal.ofReal_ne_top
  constructor
  · intro a b
    exact congrArg ENNReal.toReal riemannianEDist_comm
  · intro a b u
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin a b,fin b u⟩)
      riemannianEDist_triangle).trans_eq (ENNReal.toReal_add (fin a b) (fin b u))

variable [SecondCountableTopology G] [ChartedSpace E G] [LieGroup 𝓘(ℂ,E) ∞ G]

/-- The real-time Lie algebra in the canonical exponential chart is
exactly the image of the compact inclusion. -/
private theorem realLie_image (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hG : IsComplexReductive E G) (K : Subgroup G) [ChartedSpace X K]
    [CompactSpace K] (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E K.subtype z.1 + Complex.I • differential X E K.subtype z.2)) :
    let c := (cartanExpChart hG).choose
    Spans c K ∧ Direct c K ∧
      ∀ y : E, y ∈ c.realLie K ↔ ∃ v : X, differential X E K.subtype v = y := by
  let c := (cartanExpChart hG).choose
  let i := differential X E K.subtype
  have graph : ∀ x g, ExpGraph E G x g ↔ c.exp x = g := (cartanExpChart hG).choose_spec.1
  have hc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have he : c.realLie K = subgroupLie E G K := cartanCompactLieCoe hG c graph K hc
  have mem (u : X) : i u ∈ c.realLie K := by
    rw [he]
    exact inclusion_mem X hG K hc hi u
  have dir : Direct c K := by
    intro y hy hI
    have hm := hI 1
    rw [one_smul] at hm
    rw [he] at hy
    exact compact_imaginary_rigidity hG K K hc hc hy ((graph _ _).mpr rfl) hm
  refine ⟨?_,dir,?_⟩
  · intro y
    obtain ⟨⟨u,v⟩,hz⟩ := hsplit.surjective y
    exact ⟨i u,mem u,i v,mem v,hz.symm⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨⟨u,v⟩,hz⟩ := hsplit.surjective y
      change i u + Complex.I • i v = y at hz
      have hm : Complex.I • i v ∈ c.realLie K := by
        rw [show Complex.I • i v = y - i u by rw [← hz,add_sub_cancel_left]]
        exact (compactLie c K hc).sub_mem hy (mem u)
      have hv := dir _ (mem v) hm
      rw [hv,smul_zero,add_zero] at hz
      exact ⟨u,hz⟩
    · rintro ⟨v,rfl⟩
      exact mem v

/-- The group exponential projected to the quotient agrees at unit
time with the Riemannian exponential in the horizontal frame. -/
private theorem quotient_radial
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hG : IsComplexReductive E G) (K : Subgroup G) [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K] [CompactSpace K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K)] [SimplyConnectedSpace (G ⧸ K)]
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K))
    (hs : SmoothQuotientSections E K W)
    (g : (G ⧸ K) → W →L[ℝ] W →L[ℝ] ℝ)
    (hm : IsSmoothRiemannianMetric W g)
    (hinv : ∀ (b : G) (q : G ⧸ K) (v w : W),
          g (b • q)
            (chartDifferential W W (fun p : G ⧸ K => b • p) q v)
            (chartDifferential W W (fun p : G ⧸ K => b • p) q w) = g q v w)
    (hJ : ∀ a : G, Function.Bijective (quotientFrame X E K W a))
    (C : GeodesicallyComplete g) (hn : NPC g) (x : X) :
    distance g (QuotientGroup.mk (1:G)) (QuotientGroup.mk
      ((cartanExpChart hG).choose.exp (Complex.I • differential X E K.subtype x))) =
    Real.sqrt (g (QuotientGroup.mk (1:G)) (quotientFrame X E K W 1 x)
      (quotientFrame X E K W 1 x)) := by
  have hc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have : IsClosed (K : Set G) := hc.isClosed
  have : T2Space (G ⧸ K) := inferInstance
  have : T2Space (TangentBundle 𝓘(ℝ,W) (G ⧸ K)) := tmHausdorff
  let o : G ⧸ K := QuotientGroup.mk (1:G)
  let v := quotientFrame X E K W 1 x
  let b := GeodesicallyComplete.init o v
  have hj (a : G) : Function.Bijective (translatedFrame X E K W a) := by
    rw [← quotientFrame_eq_translatedFrame X E K W hπ hs]
    exact hJ a
  obtain ⟨f,h0,ha,ht,hd,hf⟩ := canonicalLine hG (Complex.I • differential X E K.subtype x)
  obtain ⟨r,rz,ri,re⟩ := quotient_ray X E K W hπ hs g hinv hi hj hm 1 x f h0 ha ht hd
  have hvf := (contMDiff_geodesicSpray g hn.symm hn.pos hn.smooth).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hr := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hvf ri (C.integral b) (rz.trans (C.start b).symm)
  have he := re 1
  rw [one_mul] at he
  have hv : (QuotientGroup.mk (f 1) : G ⧸ K) = C.exp o v :=
    he.symm.trans (congrArg (fun u : TangentBundle 𝓘(ℝ,W) (G ⧸ K) => u.1) (congrFun hr 1))
  rw [((cartanExpChart hG).choose_spec.1 _ _).mp hf, hv]
  let := metricENorm g
  change (riemannianEDist 𝓘(ℝ,W) o (C.exp o v)).toReal = _
  rw [C.radial_distance hn, C.log_exp hn, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- The true Riemannian distance of the invariant Hadamard metric
satisfies the Cartan displacement theorem's radial metric hypotheses.
The chart is fixed by the canonical exponential of the given group. -/
theorem cartanMetricOfQuotient
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hG : IsComplexReductive E G) (K : Subgroup G) [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K] [CompactSpace K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E K.subtype z.1 + Complex.I • differential X E K.subtype z.2))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K)] [SimplyConnectedSpace (G ⧸ K)]
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K))
    (hs : SmoothQuotientSections E K W)
    (g : (G ⧸ K) → W →L[ℝ] W →L[ℝ] ℝ)
    (hm : IsSmoothRiemannianMetric W g)
    (hinv : ∀ (b : G) (q : G ⧸ K) (v w : W),
          g (b • q)
            (chartDifferential W W (fun p : G ⧸ K => b • p) q v)
            (chartDifferential W W (fun p : G ⧸ K => b • p) q w) = g q v w)
    (hJ : ∀ a : G, Function.Bijective (quotientFrame X E K W a))
    (C : GeodesicallyComplete g) (hn : NPC g) :
    let c := (cartanExpChart hG).choose
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (h : TangentMetric c K V) (m : ImageBounds.CartanMetric c K h),
      m.d = distance g := by
  have hc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have : IsClosed (K : Set G) := hc.isClosed
  have : T2Space (G ⧸ K) := inferInstance
  let c := (cartanExpChart hG).choose
  let o : G ⧸ K := QuotientGroup.mk (1:G)
  let i := differential X E K.subtype
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  obtain ⟨e,he⟩ := euclideanForm (fun u v : W => g o u v) (hm.1 o) (hm.2.1 o)
    (by intros; simp) (by intros; simp)
  let j : X →ₗ[ℝ] V := e.toLinearMap.comp (quotientFrame X E K W 1).toLinearMap
  have hj : Function.Bijective j := e.bijective.comp (hJ 1)
  obtain ⟨q,hq,_,hI,hker⟩ := quotientCoord i hsplit j hj
  obtain ⟨span,dir,mem⟩ := realLie_image X hG K hi hsplit
  have kernel (v : E) : q v = 0 ↔ v ∈ c.realLie K := (hker v).trans (mem v).symm
  have inv : ∀ (a : G) (x y : G ⧸ K), distance g (a • x) (a • y) = distance g x y :=
    distance_smul_eq (quotientLeft_smooth E K W hπ hs) hinv
  have radial (z : E) (hz : z ∈ pSpace c K) :
      distance g o (QuotientGroup.mk (c.exp z)) = ‖q z‖ := by
    obtain ⟨y,hy,rfl⟩ := hz
    obtain ⟨x,rfl⟩ := (mem y).mp hy
    rw [hI]
    exact (quotient_radial X hG K hi W hπ hs g hm hinv hJ C hn x).trans
      (he (quotientFrame X E K W 1 x)).symm
  let h : TangentMetric c K V := ⟨q,hq,kernel,normAd_from_radial c K span q kernel _ inv radial⟩
  obtain ⟨sym,tri⟩ := quotientDistance_axioms C hn
  exact ⟨V,inferInstance,inferInstance,h,⟨hc,span,dir,distance g,sym,tri,inv,radial⟩,rfl⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
