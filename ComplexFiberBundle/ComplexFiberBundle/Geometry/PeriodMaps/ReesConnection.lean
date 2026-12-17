import ComplexFiberBundle.Geometry.PeriodMaps.ReesReframing
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodKodairaSpencer

/-! Gauss–Manin in the moving Rees frame, on a section before taking the quotient. -/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}


variable {S E I : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k}
    (c : Frame E A) {x : E} {z w : E → Pair k}

def localDR (t : ℂ) (z : E → Pair k) (y : E) : H k :=
  decode (c.loc y) t (z y)

/-- In flat coordinates the covariant derivative is ordinary differentiation.
The vertical vector is returned to the Rees frame at x. -/
def scaledGM (z : E → Pair k) (x ξ : E) (t : ℂ) : Pair k :=
  encode (c.loc x) t (t • fderiv ℂ (localDR c t z) x ξ)

def formDerivative (z : E → Pair k) (x ξ : E) : H k :=
  fderiv ℂ (fun y => (c.loc y).j (z y).1) x ξ

def liftDerivative (z : E → Pair k) (x ξ : E) : H k :=
  fderiv ℂ (fun y => (c.loc y).t (z y).2) x ξ

/-- The expression in both components obtained after cancellation. -/
def extension (z : E → Pair k) (x ξ : E) (t : ℂ) : Pair k :=
  encode (c.loc x) t (formDerivative c z x ξ + t • liftDerivative c z x ξ)

theorem extension_formula (z : E → Pair k) (x ξ : E) (t : ℂ) :
    extension c z x ξ t =
      (t • (c.loc x).r (formDerivative c z x ξ) +
        (t*t) • (c.loc x).r (liftDerivative c z x ξ),
       (c.loc x).p (formDerivative c z x ξ) + t • (c.loc x).p (liftDerivative c z x ξ)) := by
  rw [extension, encode_apply]
  simp only [map_add,map_smul,smul_add,smul_smul]

theorem localDR_diff (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x) (t : ℂ) :
    DifferentiableAt ℂ (localDR c t z) x :=
  (((c.jhol x hx).clm_apply hz.fst).const_smul t⁻¹).add ((c.thol x hx).clm_apply hz.snd)

theorem extension_nonzero (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (ξ : E) {t : ℂ} (ht : t ≠ 0) :
    scaledGM c z x ξ t = extension c z x ξ t := by
  have hj := (c.jhol x hx).clm_apply hz.fst
  have hs := (c.thol x hx).clm_apply hz.snd
  have hd : fderiv ℂ (localDR c t z) x =
      t⁻¹ • fderiv ℂ (fun y => (c.loc y).j (z y).1) x +
        fderiv ℂ (fun y => (c.loc y).t (z y).2) x :=
    ((hj.hasFDerivAt.const_smul t⁻¹).add hs.hasFDerivAt).fderiv
  rw [scaledGM,hd,add_apply,smul_apply,
    smul_add,smul_smul,mul_inv_cancel₀ ht,one_smul]
  rfl

theorem extension_hol (z : E → Pair k) (x ξ : E) (t : ℂ) :
    DifferentiableAt ℂ (extension c z x ξ) t := by
  have hi : DifferentiableAt ℂ (fun t : ℂ => t) t := differentiableAt_id
  simp_rw [show extension c z x ξ = _ from funext (extension_formula c z x ξ)]
  exact ((hi.smul_const _).add ((hi.mul hi).smul_const _)).prodMk
    ((differentiableAt_const _).add (hi.smul_const _))

theorem extension_zero (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (ξ : E) : extension c z x ξ 0 = (0,c.ks x (z x).1 ξ) := by
  simp only [extension,encode_apply,zero_smul,add_zero,formDerivative]
  rw [c.ks_extension hx hz.fst ξ]

theorem residual (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x) (ξ : E) :
    Tendsto (scaledGM c z x ξ) (𝓝[≠] 0) (𝓝 (0,c.ks x (z x).1 ξ)) := by
  rw [← extension_zero c hx hz ξ]
  apply ((extension_hol c z x ξ 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (extension_nonzero c hx hz ξ ht).symm

theorem unique_continuation (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (ξ : E) (X : ℂ → Pair k) (hX : ContinuousAt X 0)
    (h : ∀ t : ℂ, t ≠ 0 → X t = scaledGM c z x ξ t) :
    X = extension c z x ξ := by
  funext t
  by_cases ht : t = 0
  · subst t
    rw [extension_zero c hx hz ξ]
    apply tendsto_nhds_unique (hX.tendsto.mono_left (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    exact (residual c hx hz ξ).congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu using (h u hu).symm)
  · exact (h t ht).trans (extension_nonzero c hx hz ξ ht)

/-- Addition of a locally constant integral logarithm leaves the connection
unchanged in the flat marking. -/
theorem scaledGM_shift {t : ℂ} (ht : t ≠ 0) (n : ZVec k)
    (h : ∀ᶠ y in 𝓝 x, w y = z y + translation (c.loc y) t n) (ξ : E) :
    scaledGM c w x ξ t = scaledGM c z x ξ t := by
  have he : localDR c t w =ᶠ[𝓝 x] fun y => localDR c t z y + integerIn k n := by
    filter_upwards [h] with y hy
    rw [localDR,hy,map_add,translation,decode_encode _ ht]
    rfl
  rw [scaledGM,scaledGM,he.fderiv_eq,fderiv_add_const]

/-- Descent is an identity of section derivatives, with the changing lattice
differentiated at each t. -/
theorem extension_shift (hx : x ∈ c.base.target) (hz : DifferentiableAt ℂ z x)
    (hw : DifferentiableAt ℂ w x) (t : ℂ) (n : ZVec k)
    (h : ∀ᶠ y in 𝓝 x, w y = z y + translation (c.loc y) t n) (ξ : E) :
    extension c w x ξ t = extension c z x ξ t := by
  by_cases ht : t = 0
  · subst t
    rw [extension_zero c hx hz ξ,extension_zero c hx hw ξ,h.self_of_nhds]
    simp only [translation_apply,zero_smul,Prod.fst_add,add_zero]
  · rw [← extension_nonzero c hx hw ξ ht, ← extension_nonzero c hx hz ξ ht]
    exact scaledGM_shift c ht n h ξ

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
