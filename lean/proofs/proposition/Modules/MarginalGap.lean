import Target

/- The marginal entropy conjecture following (B10) in Appendix B of Thio, De Bièvre,
Barnes and Arvidsson-Shukur, arXiv:2611.04009v1. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace KD
variable {d : ℕ}

/- Use names for the local definitions of the frozen statement. The entry theorem checks definitional equality. -/
section KDModel

abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def unitaries (d : ℕ) : Set (M d) := {U | U.conjTranspose * U = 1}

def nonMub := fun (U : M d) =>
      ∃ i j : Fin d, Complex.normSq (U i j) ≠ (d : ℝ)⁻¹

def nonzeroOverlaps := fun (U : M d) =>
      ∀ i j : Fin d, U i j ≠ 0

def isDensity := fun (ρ : M d) =>
      ρ.PosSemidef ∧ Matrix.trace ρ = 1

def isUnitVector := fun (ψ : Fin d → ℂ) =>
      Finset.univ.sum (fun i => Complex.normSq (ψ i)) = 1

def projector : (Fin d → ℂ) → M d := fun (ψ : Fin d → ℂ) =>
      ((fun i j => ψ i * star (ψ j)) : M d)

def isKDPositive := fun (U ρ : M d) =>
      ∀ i j : Fin d,
        let q := star (U i j) * Finset.univ.sum (fun k => ρ i k * U k j)
        q.im = 0 ∧ 0 ≤ q.re

def shannon := fun (p : Fin d → ℝ) =>
      Finset.univ.sum (fun i => Real.negMulLog (p i))

def marginalEntropy := fun (U ρ : M d) =>
      shannon (fun i => (ρ i i).re) +
        shannon (fun j => ((U.conjTranspose * ρ * U) j j).re)

def strictGap := fun (U : M d) =>
      ∃ pureMin kdMin : ℝ,
        (∃ ψ : Fin d → ℂ,
          isUnitVector ψ ∧ marginalEntropy U (projector ψ) = pureMin) ∧
        (∀ ψ : Fin d → ℂ,
          isUnitVector ψ → pureMin ≤ marginalEntropy U (projector ψ)) ∧
        (∃ ρ : M d, isDensity ρ ∧ isKDPositive U ρ ∧ marginalEntropy U ρ = kdMin) ∧
        (∀ ρ : M d, isDensity ρ → isKDPositive U ρ → kdMin ≤ marginalEntropy U ρ) ∧
        pureMin < kdMin

def leftTranslate (U : M d) (V : Fin d → Fin d → ℂ) : Fin d → Fin d → ℂ :=
      (U * Matrix.of V : M d)

def goal (d : ℕ) := ∃ haar : MeasureTheory.Measure (Fin d → Fin d → ℂ),
      haar Set.univ = 1 ∧ haar (unitaries d) = 1 ∧
      (∀ U ∈ unitaries d, MeasureTheory.Measure.map (leftTranslate U) haar = haar) ∧
      haar {U : (M d) | U ∈ unitaries d ∧ nonzeroOverlaps U ∧ nonMub U ∧ ¬ strictGap U} = 0

abbrev V (d : ℕ) := Fin d → ℂ
abbrev P (ψ : V d) (i : Fin d) := Complex.normSq (ψ i)
def E (ψ : V d) := shannon (P ψ)
def F (U : M d) (ψ : V d) := E ψ + E (Uᴴ *ᵥ ψ)
def IsMin (U : M d) (ψ : V d) :=
  isUnitVector ψ ∧ ∀ v : V d, isUnitVector v → F U ψ ≤ F U v

lemma projector_eq (v : V d) : projector v = vecMulVec v (star v) := rfl

lemma pdiag (v : V d) (i : Fin d) : (projector v i i).re = P v i := by
  change (v i * star (v i)).re = _
  simp [Complex.mul_conj,P]

lemma row (U : M d) (ψ : V d) (i j : Fin d) :
    (projector ψ * U) i j = ψ i * star ((Uᴴ *ᵥ ψ) j) := by
  simp only [Matrix.mul_apply,projector,mulVec,dotProduct,conjTranspose_apply,star_sum,
    star_mul,star_star,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma rotated (U : M d) (ψ : V d) :
    Uᴴ * projector ψ * U = projector (Uᴴ *ᵥ ψ) := by
  ext i j
  rw [mul_assoc,Matrix.mul_apply]
  simp only [row]
  change _ = (Uᴴ *ᵥ ψ) i * star ((Uᴴ *ᵥ ψ) j)
  rw [show (Uᴴ *ᵥ ψ) i = ∑ k, Uᴴ i k * ψ k by rfl,Finset.sum_mul]
  simp [mul_assoc]

lemma pure_eval (U : M d) (v : V d) : marginalEntropy U (projector v) = F U v := by
  simp only [marginalEntropy,rotated,pdiag,F,E]

lemma norm_total (v : V d) : trace (projector v) = ((∑ i, P v i : ℝ):ℂ) := by
  rw [projector_eq,trace_vecMulVec]
  simp [dotProduct,P,Complex.mul_conj]

lemma inv {U : M d} (hu : U ∈ unitaries d) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp hu

lemma norm_rot {U : M d} (hu : U ∈ unitaries d) (ψ : V d) :
    ∑ j, P (Uᴴ *ᵥ ψ) j = ∑ i, P ψ i := by
  apply Complex.ofReal_injective
  rw [← norm_total,← norm_total,← rotated,trace_mul_comm,← mul_assoc U Uᴴ,
    inv hu,one_mul]

end KDModel

/- Rescale an arbitrary nonzero vector to the unit sphere to obtain an unconstrained minimum. -/
section Scaling

def N (v : V d) : ℝ := ∑ i, P v i

lemma nm_mul (x y : ℝ) :
    Real.negMulLog (x*y) = x*Real.negMulLog y + y*Real.negMulLog x := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  simp only [Real.negMulLog, Real.log_mul hx hy]
  ring

lemma scaleN (x : ℝ) (v : V d) : N ((x:ℂ) • v) = x^2 * N v := by
  simp [N,P,Finset.mul_sum,pow_two]

lemma scaleE (x : ℝ) (v : V d) :
    E ((x:ℂ) • v) = x^2 * E v + N v * Real.negMulLog (x^2) := by
  simp [E,shannon,P,N,pow_two,nm_mul,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]

lemma scaleF {U : M d} (hu : U ∈ unitaries d) (x : ℝ) (v : V d) :
    F U ((x:ℂ) • v) = x^2 * F U v + 2*N v*Real.negMulLog (x^2) := by
  have he : N (Uᴴ *ᵥ v) = N v := norm_rot hu _
  rw [F,mulVec_smul,scaleE,scaleE,he,F]
  ring

lemma n_nonneg (v : V d) : 0 ≤ N v := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma n_zero {v : V d} (h : N v = 0) : v = 0 := by
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (s:=Finset.univ) (f:=P v) (fun i _ => Complex.normSq_nonneg _)).mp h
  exact funext fun i => Complex.normSq_eq_zero.mp (e i (Finset.mem_univ _))

lemma homogeneous {U : M d} (hu : U ∈ unitaries d) {m : ℝ}
    (h : ∀ v : V d, isUnitVector v → m ≤ F U v) (w : V d) :
    m * N w + 2*Real.negMulLog (N w) ≤ F U w := by
  by_cases hz : N w = 0
  · rw [hz,n_zero hz]
    simp [F,E,shannon,P]
  have hp := lt_of_le_of_ne (n_nonneg w) (Ne.symm hz)
  let x := (√(N w))⁻¹
  let v := (x:ℂ) • w
  have he : N v = 1 := by
    rw [show v = (x:ℂ) • w by rfl,scaleN]
    unfold x
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hz]
  have eq : F U w = N w * F U v + 2*Real.negMulLog (N w) := by
    have hh := scaleF hu (√(N w)) v
    rw [Real.sq_sqrt hp.le,he,mul_one] at hh
    unfold v x at hh
    rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one,
      one_smul] at hh
    exact hh
  rw [eq,mul_comm m]
  exact add_le_add (mul_le_mul_of_nonneg_left (h v he) hp.le) le_rfl

end Scaling

/- Differentiate entropy along amplitude paths, including coordinates that vanish at the minimum. -/
section Variation

open Filter Topology
def dot (x y : ℂ) := (star x * y).re

lemma dP (x y : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.normSq (x+t*y)) (2*dot x y) 0 := by
  have he : (fun t : ℝ => Complex.normSq (x+t*y)) =
    (fun t : ℝ => Complex.normSq x + t*(2*dot x y) + t^2*Complex.normSq y) := by
    funext t
    simp [dot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  have h := hasDerivAt_id' (0:ℝ)
  simpa [Pi.add_def] using! ((h.mul_const (2*dot x y)).const_add (Complex.normSq x)).add
    ((h.pow 2).mul_const (Complex.normSq y))

lemma dE_zero (a : ℝ) :
    HasDerivAt (fun t : ℝ => Real.negMulLog (t^2*a)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Continuous (fun t : ℝ => t*Real.negMulLog a + 2*a*Real.negMulLog t) := by
    have := Real.continuous_negMulLog
    fun_prop
  have hh := h.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  simp only [zero_mul, Real.negMulLog_zero,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,Real.negMulLog_zero,sub_zero,
    smul_eq_mul,nm_mul,pow_two]
  field_simp
  ring

lemma dE (x y : ℂ) :
    HasDerivAt (fun t : ℝ => Real.negMulLog (Complex.normSq (x+t*y)))
    ((-Real.log (Complex.normSq x)-1)*(2*dot x y)) 0 := by
  by_cases hx : x=0
  · subst x
    simpa [dot,pow_two] using dE_zero (Complex.normSq y)
  have hne : Complex.normSq (x+((0:ℝ):ℂ)*y) ≠ 0 := by simpa using hx
  simpa [Function.comp_def] using! (Real.hasDerivAt_negMulLog hne).comp (0:ℝ) (dP x y)

def path (v w : V d) (t : ℝ) := v+(t:ℂ) • w
def D (v w : V d) := ∑ i, ((-Real.log (P v i)-1)*(2*dot (v i) (w i)))
def DN (v w : V d) := ∑ i, 2*dot (v i) (w i)

lemma pathE (v w : V d) :
    HasDerivAt (fun t => E (path v w t)) (D v w) 0 :=
  HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => dE (v i) (w i))

lemma pathN (v w : V d) :
    HasDerivAt (fun t => N (path v w t)) (DN v w) 0 :=
  HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => dP (v i) (w i))

lemma station {U : M d} (hu : U ∈ unitaries d) {v : V d} (h : IsMin U v) (w : V d) :
    D v w + D (Uᴴ *ᵥ v) (Uᴴ *ᵥ w) = (F U v - 2)*DN v w := by
  have hp : path v w 0 = v := by simp [path]
  have hn : N v = 1 := h.1
  have hd : HasDerivAt (fun t => F U (path v w t))
      (D v w + D (Uᴴ *ᵥ v) (Uᴴ *ᵥ w)) 0 := by
    simp only [F,path,mulVec_add,mulVec_smul]
    simpa only [path,Pi.add_def] using!
      (pathE v w).add (pathE (Uᴴ *ᵥ v) (Uᴴ *ᵥ w))
  have hl := (Real.hasDerivAt_negMulLog
    (show N (path v w 0) ≠ 0 by rw [hp,hn]; norm_num)).comp (0:ℝ) (pathN v w)
  let g (t : ℝ) := F U (path v w t) -
    (F U v * N (path v w t) + 2*Real.negMulLog (N (path v w t)))
  have hg : IsLocalMin g 0 := by
    apply Eventually.of_forall
    intro t
    change g 0 ≤ g t
    unfold g
    rw [hp,hn,Real.negMulLog_one,mul_one,mul_zero,add_zero,sub_self,sub_nonneg]
    exact homogeneous hu h.2 _
  have he := hg.hasDerivAt_eq_zero (hd.sub (((pathN v w).const_mul (F U v)).add (hl.const_mul 2)))
  rw [hp,hn,Real.log_one] at he
  linarith

end Variation

/- Test stationarity in both bases to get the two families of weighted sums. -/
section Rows

def Q (U : M d) (v : V d) (i j : Fin d) : ℝ :=
  dot ((Uᴴ *ᵥ v) j) (star (U i j) * v i)

lemma complexQ (U : M d) (v : V d) (i j : Fin d) :
    star (U i j) * ∑ k, projector v i k * U k j =
      star ((Uᴴ *ᵥ v) j) * (star (U i j) * v i) := by
  rw [← Matrix.mul_apply,row]
  ring

lemma qswap {U : M d} (hu : U ∈ unitaries d) (v : V d) (i j : Fin d) :
    Q Uᴴ (Uᴴ *ᵥ v) j i = Q U v i j := by
  rw [Q,Q,conjTranspose_conjTranspose,mulVec_mulVec,inv hu,one_mulVec,conjTranspose_apply,
    star_star]
  unfold dot
  rw [← Complex.conj_re (star (v i) * _)]
  simp only [← Complex.star_def,star_mul',star_star]
  ring_nf

lemma qsum {U : M d} (hu : U ∈ unitaries d) (v : V d) (i : Fin d) :
    ∑ j, Q U v i j = P v i := by
  have he := congrArg (fun w : V d => w i)
    (show U *ᵥ (Uᴴ *ᵥ v) = v by rw [mulVec_mulVec,inv hu,one_mulVec])
  change ∑ j, U i j * (Uᴴ *ᵥ v) j = v i at he
  have h1 := congrArg (fun a : ℂ => (star a * v i).re) he
  simp only [star_sum,Finset.sum_mul,Complex.re_sum,star_mul] at h1
  unfold Q dot
  simp only [← mul_assoc]
  rw [h1,mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

lemma col_sum {U : M d} (hu : U ∈ unitaries d) (v : V d) (j : Fin d) :
    ∑ i, Q U v i j = P (Uᴴ *ᵥ v) j := by
  simp_rw [← qswap hu v]
  exact qsum (U:=Uᴴ) (by change Uᴴᴴ * Uᴴ = 1; rw [conjTranspose_conjTranspose,inv hu]) _ _

def gap (U : M d) (v : V d) (i j : Fin d) :=
  -Real.log (P v i) - Real.log (P (Uᴴ *ᵥ v) j) - F U v

lemma row_eq {U : M d} (hu : U ∈ unitaries d) {v : V d} (h : IsMin U v) (i : Fin d) :
    ∑ j, gap U v i j * Q U v i j = 0 := by
  let w : V d := Pi.single i (v i)
  have hd (j : Fin d) : dot ((Uᴴ *ᵥ v) j) ((Uᴴ *ᵥ w) j) = Q U v i j := by
    unfold w
    rw [mulVec,mulVec,dotProduct_single,conjTranspose_apply]
    rfl
  have hn : DN v w = 2*P v i := by
    rw [DN,Finset.sum_eq_single i]
    · simp [w,dot,P,Complex.normSq_apply]
    · intro k _ hk
      simp [w,hk,dot]
    · simp
  have he : D v w = (-Real.log (P v i)-1)*(2*P v i) := by
    rw [D,Finset.sum_eq_single i]
    · simp [w,dot,P,Complex.normSq_apply]
    · intro k _ hk
      simp [w,hk,dot]
    · simp
  have ha := station hu h w
  rw [hn,he,D] at ha
  simp_rw [hd] at ha
  have hb : ∑ j, gap U v i j * Q U v i j =
      (-Real.log (P v i)+1-F U v)*P v i +
        (∑ j, (-Real.log (P (Uᴴ *ᵥ v) j)-1)*(2*Q U v i j))/2 := by
    conv => rhs; lhs; rhs; rw [← qsum hu v i]
    rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold gap
    ring
  rw [hb]
  linarith


lemma back {U : M d} (hu : U ∈ unitaries d) (v : V d) :
    Uᴴᴴ *ᵥ (Uᴴ *ᵥ v) = v := by rw [conjTranspose_conjTranspose,mulVec_mulVec,inv hu,one_mulVec]

lemma col_eq {U : M d} (hu : U ∈ unitaries d) {v : V d} (h : IsMin U v) (j : Fin d) :
    ∑ i, gap U v i j * Q U v i j = 0 := by
  have ha : Uᴴ ∈ unitaries d := by change Uᴴᴴ * Uᴴ=1; rw [conjTranspose_conjTranspose,inv hu]
  have hf : F Uᴴ (Uᴴ *ᵥ v) = F U v := by rw [F,F,back hu,add_comm]
  have hm : IsMin Uᴴ (Uᴴ *ᵥ v) := by
    refine ⟨(norm_rot hu v).trans h.1,?_⟩
    intro w hw
    have he := h.2 (Uᴴᴴ *ᵥ w) ((norm_rot ha w).trans hw)
    rw [hf]
    apply he.trans
    unfold F
    rw [conjTranspose_conjTranspose,mulVec_mulVec,show Uᴴ * U = 1 from hu,one_mulVec,add_comm]
  have hgap (i : Fin d) : gap Uᴴ (Uᴴ *ᵥ v) j i = gap U v i j := by
    rw [gap,gap,back hu,hf]
    ring
  have he := row_eq ha hm j
  simpa only [hgap,qswap hu] using he

end Rows

/- The weighted sum of squared gaps vanishes. Positivity forces equality on the entire support rectangle. -/
section Uniform

lemma qnorm {U : M d} {v : V d} (hk : isKDPositive U (projector v)) (i j : Fin d) :
    Q U v i j = ‖(Uᴴ *ᵥ v) j‖ * (‖U i j‖ * ‖v i‖) := by
  have he := hk i j
  dsimp only at he
  rw [complexQ] at he
  generalize hz : star ((Uᴴ *ᵥ v) j) * (star (U i j) * v i) = z at he
  have hz' : (z.re:ℂ) = z := by apply Complex.ext <;> simp [he.1]
  have hn : ‖z‖ = z.re := by
    conv => lhs; rw [← hz']
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he.2]
  unfold Q dot
  rw [hz,← hn,← hz,norm_mul,norm_mul,norm_star,norm_star]

lemma variance {U : M d} (hu : U ∈ unitaries d) {v : V d} (h : IsMin U v) :
    ∑ i, ∑ j, (gap U v i j)^2*Q U v i j = 0 := by
  let a := fun i => -Real.log (P v i)
  let b := fun j => -Real.log (P (Uᴴ *ᵥ v) j)-F U v
  have he (i j : Fin d) : (gap U v i j)^2*Q U v i j =
      a i * (gap U v i j * Q U v i j) + b j * (gap U v i j * Q U v i j) := by
    unfold a b gap
    ring
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => b j * (gap U v i j * Q U v i j))]
  simp_rw [← Finset.mul_sum,row_eq hu h,col_eq hu h,mul_zero]
  simp

lemma forced {U : M d} (hu : U ∈ unitaries d) (hn : nonzeroOverlaps U)
    {v : V d} (h : IsMin U v) (hk : isKDPositive U (projector v))
    {i j : Fin d} (hi : v i ≠ 0) (hj : (Uᴴ *ᵥ v) j ≠ 0) :
    gap U v i j = 0 := by
  have hp (k l : Fin d) : 0 ≤ gap U v k l ^ 2 * Q U v k l := by
    rw [qnorm hk]; positivity
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun l _ => hp k l))).mp
    (variance hu h) i (Finset.mem_univ i)
  have f := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hp i l)).mp e j (Finset.mem_univ j)
  have hq : Q U v i j ≠ 0 := by
    rw [qnorm hk]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hj) (mul_ne_zero (norm_ne_zero_iff.mpr (hn i j))
      (norm_ne_zero_iff.mpr hi))
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp f).resolve_right hq)

def flat (v : V d) := ∀ i k, v i ≠ 0 → v k ≠ 0 → P v i = P v k

lemma some_entry {v : V d} (h : isUnitVector v) : ∃ i, v i ≠ 0 := by
  by_contra! he
  simp [isUnitVector,he] at h

theorem uniform {U : M d} (hu : U ∈ unitaries d) (hn : nonzeroOverlaps U)
    {v : V d} (h : IsMin U v) (hk : isKDPositive U (projector v)) :
    flat v ∧ flat (Uᴴ *ᵥ v) := by
  obtain ⟨i,hi⟩ := some_entry h.1
  obtain ⟨j,hj⟩ := some_entry (v:=Uᴴ *ᵥ v) ((norm_rot hu _).trans h.1)
  have he := @forced d U hu hn v h hk
  unfold gap at he
  constructor
  · intro a b ha hb
    apply Real.log_injOn_pos (Complex.normSq_pos.mpr ha) (Complex.normSq_pos.mpr hb)
    linarith only [he ha hj,he hb hj]
  · intro a b ha hb
    apply Real.log_injOn_pos (Complex.normSq_pos.mpr ha) (Complex.normSq_pos.mpr hb)
    linarith only [he hi ha,he hi hb]

end Uniform

/- Flat marginals and alignment of the phases determine a sum of moduli in a column. -/
section Exceptional

def supp (v : V d) := Finset.univ.filter (fun i => v i ≠ 0)
def amp (S : Finset (Fin d)) := √((S.card : ℝ)⁻¹)

lemma flat_amp {v : V d} (hv : isUnitVector v) (hf : flat v)
    {i : Fin d} (hi : v i ≠ 0) : ‖v i‖ = amp (supp v) := by
  have he : (supp v).card * P v i = (1:ℝ) := by
    calc
      _ = ∑ _k ∈ supp v, P v i := by rw [Finset.sum_const,nsmul_eq_mul]
      _ = ∑ k ∈ supp v, P v k := Finset.sum_congr rfl fun k hk =>
        hf i k hi (Finset.mem_filter.mp hk).2
      _ = ∑ k, P v k := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k hk h
        have hz : v k = 0 := by by_contra hn; exact h (Finset.mem_filter.mpr ⟨hk,hn⟩)
        simp [P,hz]
      _ = 1 := hv
  have eq : P v i = ((supp v).card : ℝ)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right he
  unfold amp
  rw [← eq,P,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

def exceptional (U : M d) :=
  ∃ (S T : Finset (Fin d)) (j : Fin d), S.Nonempty ∧
    ∑ i ∈ S, ‖U i j‖ = amp T / amp S

theorem pure_exceptional {U : M d} (hu : U ∈ unitaries d) (hn : nonzeroOverlaps U)
    {v : V d} (h : IsMin U v) (hk : isKDPositive U (projector v)) : exceptional U := by
  obtain ⟨ha,hb⟩ := uniform hu hn h hk
  obtain ⟨i,hi⟩ := some_entry h.1
  let w := Uᴴ *ᵥ v
  have hw : isUnitVector w := (norm_rot hu v).trans h.1
  obtain ⟨j,hj⟩ := some_entry hw
  have e := flat_amp hw hb hj
  have e' := flat_amp h.1 ha hi
  refine ⟨supp v,supp w,j,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,?_⟩
  have hs : (∑ i ∈ supp v, ‖U i j‖) * amp (supp v) * ‖w j‖ = ‖w j‖^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    change _ = P (Uᴴ *ᵥ v) j
    rw [← col_sum hu v j,Finset.sum_mul,Finset.sum_mul]
    calc
      _ = ∑ k ∈ supp v, Q U v k j := by
        apply Finset.sum_congr rfl
        intro k hk'
        rw [qnorm hk,flat_amp h.1 ha (Finset.mem_filter.mp hk').2]
        unfold w
        ring
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k hk' hk''
        have hz : v k = 0 := by by_contra h0; exact hk'' (Finset.mem_filter.mpr ⟨hk',h0⟩)
        rw [qnorm hk,hz,norm_zero,mul_zero,mul_zero]
  rw [← e,eq_div_iff (e' ▸ norm_ne_zero_iff.mpr hi : amp (supp v) ≠ 0)]
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hj) (hs.trans (sq _))

end Exceptional

/- The equality case of strict Jensen fixes the first marginal of every component of positive weight. -/
section Ensemble

variable {ι : Type} [Fintype ι]

lemma jensen {a : ι → ℝ} (h : ∀ k, 0 ≤ a k) (hw : ∑ k, a k = 1)
    {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∑ k, a k * Real.negMulLog (x k) ≤ Real.negMulLog (∑ k, a k*x k) ∧
    (Real.negMulLog (∑ k, a k*x k) ≤ ∑ k, a k * Real.negMulLog (x k) →
       ∀ k, a k ≠ 0 → x k = ∑ l, a l*x l) := by
  have hm : ∀ k ∈ Finset.univ, x k ∈ Set.Ici (0:ℝ) := fun k _ => hx k
  have hp : ∀ k ∈ Finset.univ, 0 ≤ a k := fun k _ => h k
  have he := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum hp hw hm
  exact ⟨he,fun hh k ha =>
    (Real.strictConcaveOn_negMulLog.map_sum_eq_iff' hp hw hm).mp (le_antisymm hh he)
      k (Finset.mem_univ _) ha⟩

lemma marginal {a : ι → ℝ} (h : ∀ k, 0 ≤ a k) (hw : ∑ k, a k = 1) (v : ι → V d) :
    ∑ k, a k * E (v k) ≤ shannon (fun i => ∑ k, a k * P (v k) i) ∧
    (shannon (fun i => ∑ k, a k * P (v k) i) ≤ ∑ k, a k * E (v k) →
       ∀ k, a k ≠ 0 → ∀ i, P (v k) i = ∑ l, a l*P (v l) i) := by
  have hj (i : Fin d) := jensen h hw (x:=fun k => P (v k) i)
    (fun k => Complex.normSq_nonneg _)
  simp only [E,shannon,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=ι))]
  refine ⟨Finset.sum_le_sum fun i _ => (hj i).1,?_⟩
  intro he k hk i
  apply (hj i).2 _ k hk
  by_contra! hh
  exact he.not_gt (Finset.sum_lt_sum (fun i _ => (hj i).1) ⟨i,Finset.mem_univ _,hh⟩)

def mixture (a : ι → ℝ) (v : ι → V d) : M d := ∑ k, (a k:ℂ) • projector (v k)

lemma mix_entropy (U : M d) (a : ι → ℝ) (v : ι → V d) :
    marginalEntropy U (mixture a v) = shannon (fun i => ∑ k, a k*P (v k) i) +
      shannon (fun i => ∑ k, a k*P (Uᴴ *ᵥ v k) i) := by
  simp only [mixture,marginalEntropy,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
    smul_mul_assoc,rotated,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.re_sum,
    Complex.re_ofReal_mul,pdiag]

lemma mix_min (U : M d) {m : ℝ} (hmin : ∀ w : V d, isUnitVector w → m ≤ F U w)
    {a : ι → ℝ} (h : ∀ k, 0 ≤ a k) (hw : ∑ k, a k = 1) (v : ι → V d)
    (hv : ∀ k, a k ≠ 0 → isUnitVector (v k)) :
    m ≤ marginalEntropy U (mixture a v) ∧
    (marginalEntropy U (mixture a v) ≤ m →
       ∀ k, a k ≠ 0 → ∀ i, P (v k) i = ∑ l, a l*P (v l) i) := by
  have hl : m ≤ ∑ k, a k * F U (v k) := by
    calc
      _ = ∑ k, a k*m := by rw [← Finset.sum_mul,hw,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        by_cases e : a k = 0
        · simp [e]
        exact mul_le_mul_of_nonneg_left (hmin _ (hv k e)) (h k)
  simp only [F,mul_add,Finset.sum_add_distrib] at hl
  obtain ⟨h1,h2⟩ := marginal h hw v
  have h3 := (marginal h hw (fun k => Uᴴ *ᵥ v k)).1
  rw [mix_entropy]
  refine ⟨hl.trans (add_le_add h1 h3),fun he => h2 ?_⟩
  linarith only [hl,h3,he]

end Ensemble

/- Turn a positive factorization into a normalized ensemble. -/
section Factor

open scoped MatrixOrder
lemma factor {ρ : M d} (h : ρ.PosSemidef) :
    ∃ w : Fin d → V d, ρ = ∑ i, projector (w i) := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun k i => Aᴴ i k,?_⟩
  rw [hA]
  ext i j
  simp [Matrix.sum_apply,projector,Matrix.mul_apply,Matrix.star_eq_conjTranspose]

def unit (v : V d) := (((√(N v))⁻¹:ℝ):ℂ) • v

lemma normalize {v : V d} (h : N v ≠ 0) : isUnitVector (unit v) := by
  change N (unit v) = 1
  rw [unit,scaleN,inv_pow,Real.sq_sqrt (n_nonneg _),inv_mul_cancel₀ h]

lemma recover (v : V d) : (N v:ℂ) • projector (unit v) = projector v := by
  by_cases h : N v = 0
  · rw [h,n_zero h,Complex.ofReal_zero,zero_smul]
    ext i j
    simp [projector]
  have he : N v * ((√(N v))⁻¹)^2 = 1 := by rw [inv_pow,Real.sq_sqrt (n_nonneg _),mul_inv_cancel₀ h]
  have he' := congrArg Complex.ofReal he
  push_cast at he'
  ext i j
  simp [projector,unit]
  linear_combination (v i * (starRingEnd ℂ) (v j)) * he'

variable {ι : Type} [Fintype ι]
lemma sum_diag (w : ι → V d) (i : Fin d) :
    ((∑ k, projector (w k)) i i).re = ∑ k, P (w k) i := by
  simp only [Matrix.sum_apply,Complex.re_sum,pdiag]

lemma ensemble_eq {ρ : M d} (hρ : isDensity ρ)
    {w : ι → V d} (he : ρ = ∑ k, projector (w k))
    (U : M d) {m : ℝ} (hmin : ∀ v : V d, isUnitVector v → m ≤ F U v)
    (heq : marginalEntropy U ρ ≤ m) (k : ι) (hk : N (w k) ≠ 0) (i : Fin d) :
    P (unit (w k)) i = (ρ i i).re := by
  let a := fun l => N (w l)
  let v := fun l => unit (w l)
  have hw : ∑ l, a l = 1 := by
    have ht := hρ.2
    rw [he,trace_sum] at ht
    simp only [norm_total,← Complex.ofReal_sum] at ht
    exact Complex.ofReal_injective (ht.trans Complex.ofReal_one.symm)
  have hr : ρ = mixture a v := by
    simp only [mixture,a,v,recover,he]
  rw [hr] at heq
  have hj := (mix_min U hmin (fun l => n_nonneg (w l)) hw v (fun _ h => normalize h)).2
    heq k hk i
  rw [hr]
  simp only [mixture,Matrix.sum_apply,Complex.re_sum,Matrix.smul_apply,smul_eq_mul,
    Complex.re_ofReal_mul,pdiag]
  exact hj

end Factor

/- Separate a single vector at a positive diagonal entry. All other vectors vanish there. -/
section RankOne

lemma isolate (w : Fin d → V d) (i : Fin d) (h : 0 < ∑ k, P (w k) i) :
    ∃ (v : V d) (u : Fin d → V d), (∀ k, u k i = 0) ∧
      ∑ k, projector (w k) = projector v + ∑ k, projector (u k) := by
  let x := √(∑ k, P (w k) i)
  have hx : 0 < x := Real.sqrt_pos.mpr h
  let b : V d := fun k => w k i / (x:ℂ)
  have he : ∑ k, P b k = 1 := by
    have h0 : x^2 = ∑ k, P (w k) i := Real.sq_sqrt h.le
    simp only [b,P,Complex.normSq_div,Complex.normSq_ofReal,← Finset.sum_div]
    rw [← pow_two, h0]
    exact div_self h.ne'
  let v : V d := fun j => ∑ k, w k j * star (b k)
  let u := fun k => w k - (b k) • v
  have hv : v i = (x:ℂ) := by
    have hh (k) : w k i = (x:ℂ)*b k := by unfold b; field_simp
    change (∑ k, w k i * star (b k)) = _
    simp_rw [hh,mul_assoc,Complex.star_def,Complex.mul_conj]
    rw [← Finset.mul_sum,← Complex.ofReal_sum,show ∑ k, Complex.normSq (b k) = 1 from he]
    simp
  have hu (k) : u k i = 0 := by
    simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hv,b]
    field_simp
    ring
  refine ⟨v,u,hu,?_⟩
  have hz : ∑ k, b k * star (b k) = 1 := by
    simp_rw [Complex.star_def,Complex.mul_conj]
    rw [← Complex.ofReal_sum,show ∑ k, Complex.normSq (b k)=1 from he,Complex.ofReal_one]
  ext a c
  have eq (k) : projector (u k) a c = projector (w k) a c -
      (w k a * star (b k))*star (v c) - v a * star (w k c * star (b k)) +
      (b k*star (b k)) * (v a * star (v c)) := by
    simp only [projector,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,star_sub,star_mul',star_star]
    ring
  simp only [Matrix.sum_apply,Matrix.add_apply,eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,hz,← star_sum]
  change _ = v a * star (v c) + (_ - v a * star (v c) - v a * star (v c) + 1 * (v a * star (v c)))
  ring

theorem rank_one {ρ : M d} (hρ : isDensity ρ)
    (U : M d) {m : ℝ} (hmin : ∀ v : V d, isUnitVector v → m ≤ F U v)
    (heq : marginalEntropy U ρ ≤ m) : ∃ v : V d, isUnitVector v ∧ ρ = projector v := by
  obtain ⟨w,hw⟩ := factor hρ.1
  have hsum : (∑ i, (ρ i i).re) = 1 := by
    rw [← Complex.re_sum]
    exact congrArg Complex.re hρ.2
  have hex : ∃ i, 0 < (ρ i i).re := by
    by_contra! hn
    have hle : ∑ i, (ρ i i).re ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨i,hi⟩ := hex
  have hi' := hi
  rw [hw,sum_diag] at hi'
  obtain ⟨v,u,hu,he⟩ := isolate w i hi'
  let f : Option (Fin d) → V d := fun k => k.elim v u
  have hr : ρ = ∑ k, projector (f k) := by
    rw [Fintype.sum_option,hw,he]
    rfl
  have hz (k) : u k = 0 := by
    apply n_zero
    by_contra hn
    have hh : P (unit (u k)) i = (ρ i i).re := ensemble_eq hρ hr U hmin heq (some k) hn i
    simp [P,unit,hu] at hh
    linarith
  have hv : ρ = projector v := by
    rw [hw,he]
    have hp (k) : projector (u k) = 0 := by ext; simp [projector,hz]
    simp [hp]
  refine ⟨v,?_,hv⟩
  have ht := hρ.2
  rw [hv,norm_total] at ht
  exact Complex.ofReal_injective (ht.trans Complex.ofReal_one.symm)

end RankOne

/- Attainment on compact sets reduces failure of strict separation to the exceptional column equality. -/
section Minima

lemma bound {v : V d} (h : N v ≤ 1) (i : Fin d) : v i ∈ Metric.closedBall (0:ℂ) 1 := by
  have he := (Finset.single_le_sum (f:=P v) (fun k _ => Complex.normSq_nonneg _)
    (Finset.mem_univ i)).trans h
  rw [Metric.mem_closedBall,dist_zero_right]
  rw [P,Complex.normSq_eq_norm_sq] at he
  nlinarith

def box (d : ℕ) : Set (V d) := Set.pi Set.univ (fun _ => Metric.closedBall 0 1)
lemma compact_box (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi fun _ => isCompact_closedBall _ _

lemma unit_compact (d : ℕ) : IsCompact {v : V d | isUnitVector v} := by
  apply (compact_box d).of_isClosed_subset
  · unfold isUnitVector
    apply isClosed_eq _ continuous_const
    fun_prop
  · intro v hv i _
    exact bound (le_of_eq hv) i

lemma proj_cont (d : ℕ) : Continuous (projector (d:=d)) := by
  apply continuous_matrix
  intro i j
  simp only [projector]
  fun_prop

lemma entropy_cont (U : M d) : Continuous (marginalEntropy U) := by
  have hc := Real.continuous_negMulLog
  unfold marginalEntropy shannon
  fun_prop

lemma kd_closed (U : M d) : IsClosed {ρ : M d | isDensity ρ ∧ isKDPositive U ρ} := by
  apply IsClosed.inter
  · apply IsClosed.inter Matrix.posSemidef_is_closed
    apply isClosed_eq _ continuous_const
    fun_prop
  · change IsClosed {ρ : M d | isKDPositive U ρ}
    simp only [isKDPositive,Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      fun_prop
    · change IsClosed {ρ : M d | 0 ≤ (star (U i j) * ∑ k, ρ i k * U k j).re}
      apply isClosed_le continuous_const
      fun_prop

lemma kd_compact (U : M d) : IsCompact {ρ : M d | isDensity ρ ∧ isKDPositive U ρ} := by
  let f := fun w : Fin d → V d => ∑ k, projector (w k)
  have hf : Continuous f := by
    unfold f
    exact continuous_finsetSum _ fun k _ => (proj_cont d).comp (continuous_apply k)
  have hcompact := (isCompact_univ_pi (ι:=Fin d) (fun _ => compact_box d)).image hf
  apply hcompact.of_isClosed_subset (kd_closed U)
  intro ρ hρ
  obtain ⟨w,hw⟩ := factor hρ.1.1
  have ht := hρ.1.2
  rw [hw,trace_sum] at ht
  simp only [norm_total,← Complex.ofReal_sum] at ht
  have he : ∑ k, N (w k) = 1 := Complex.ofReal_injective (ht.trans Complex.ofReal_one.symm)
  refine ⟨w,?_,hw.symm⟩
  intro k _ i _
  exact bound ((Finset.single_le_sum (f:=fun l => N (w l)) (fun l _ => n_nonneg _)
    (Finset.mem_univ k)).trans he.le) i

lemma basis_feasible (U : M d) (i : Fin d) :
    isUnitVector (Pi.single i 1) ∧ isDensity (projector (Pi.single i 1)) ∧
    isKDPositive U (projector (Pi.single i 1)) := by
  let v : V d := Pi.single i 1
  have hv : isUnitVector v := by simp [isUnitVector,v,Pi.single_apply]
  refine ⟨hv,⟨?_,?_⟩,?_⟩
  · rw [projector_eq]
    exact posSemidef_vecMulVec_self_star _
  · rw [norm_total,show ∑ k, P v k = 1 from hv,Complex.ofReal_one]
  · intro k j
    dsimp only
    rw [complexQ,mulVec,dotProduct_single,conjTranspose_apply]
    by_cases he : k = i
    · subst k
      simp [Complex.mul_conj,Complex.normSq_nonneg]
    · simp [he]

theorem deterministic {U : M d} (hd : 2 ≤ d) (hu : U ∈ unitaries d) (hn : nonzeroOverlaps U)
    (he : ¬ exceptional U) : strictGap U := by
  obtain ⟨hb,hρ,hk⟩ := basis_feasible U ⟨0,by omega⟩
  obtain ⟨v,hv,hm⟩ := (unit_compact d).exists_isMinOn ⟨_,hb⟩
    ((entropy_cont U).comp (proj_cont d)).continuousOn
  obtain ⟨ρ,h,hl⟩ := (kd_compact U).exists_isMinOn ⟨_,hρ,hk⟩ (entropy_cont U).continuousOn
  have hmin (w : V d) (hw : isUnitVector w) : F U v ≤ F U w := by
    simpa only [Set.mem_ofPred_eq,Function.comp_apply,pure_eval] using hm hw
  refine ⟨F U v,marginalEntropy U ρ,⟨v,hv,pure_eval U v⟩,fun w hw => ?_,
    ⟨ρ,h.1,h.2,rfl⟩,fun σ hs ht => hl (show σ ∈ _ from ⟨hs,ht⟩),?_⟩
  · rw [pure_eval]; exact hmin _ hw
  by_contra! hle
  obtain ⟨w,hw,rfl⟩ := rank_one h.1 U hmin hle
  rw [pure_eval] at hle
  exact he (pure_exceptional hu hn ⟨hw,fun u hu' => hle.trans (hmin u hu')⟩ h.2)

end Minima

/- Mix two rows by a normalized unitary with parameter t + i t². -/
section Rotate

def z (t : ℝ) : ℂ := t + (t:ℂ)^2*Complex.I
def r (t : ℝ) := (√(1+Complex.normSq (z t)))⁻¹

lemma rpos (t : ℝ) : 0 < r t := by
  have := Complex.normSq_nonneg (z t)
  unfold r
  positivity

lemma rsq (t : ℝ) : r t ^ 2 * (1+Complex.normSq (z t)) = 1 := by
  have := Complex.normSq_nonneg (z t)
  rw [r,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

def R (i k : Fin d) (t : ℝ) : M d := Matrix.of fun a b =>
  let e := (1:M d)
  if a=i then (r t:ℂ) * (e i b + z t * e k b)
  else if a=k then (r t:ℂ) * (e k b - star (z t) * e i b)
  else e a b

lemma act (i k : Fin d) (t : ℝ) (A : M d) (a j : Fin d) :
    (R i k t * A) a j =
      if a=i then (r t:ℂ) * (A i j + z t * A k j)
      else if a=k then (r t:ℂ) * (A k j - star (z t) * A i j)
      else A a j := by
  have h (l : Fin d) : (∑ b, (1:M d) l b * A b j) = A l j := by
    rw [← Matrix.mul_apply,one_mul]
  simp only [Matrix.mul_apply,R,of_apply]
  split_ifs <;> simp only [mul_assoc,add_mul,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,h]

lemma rot {i k : Fin d} (hne : i ≠ k) (t : ℝ) : R i k t ∈ unitaries d := by
  have h : (r t:ℂ)^2 * (1+z t * star (z t))=1 := by
    rw [Complex.star_def,Complex.mul_conj]
    exact_mod_cast rsq t
  rw [Complex.star_def] at h
  apply mul_eq_one_comm.mp
  change R i k t * (R i k t)ᴴ = 1
  ext a b
  rw [act]
  by_cases hi : a = i
  · subst a
    by_cases hj : b=i
    · subst b
      simp [R,hne,hne.symm]
      linear_combination h
    by_cases hk : b=k
    · subst b
      simp [R,hne,hne.symm]
      ring_nf
      simp
    simp [R,one_apply,hj,hk,Ne.symm hj]
  by_cases hk : a = k
  · subst a
    by_cases hj : b=i
    · subst b
      simp [R,hne,hne.symm]
      ring_nf
      simp
    by_cases hb : b=k
    · subst b
      simp [R,hne,hne.symm]
      linear_combination h
    simp [R,one_apply,hi,hj,hb,Ne.symm hb]
  rw [ite_eq_right hi,ite_eq_right hk,conjTranspose_apply]
  by_cases hj : b=i
  · subst b
    simp [R,one_apply,hi,Ne.symm hi,Ne.symm hk]
  by_cases hb : b=k
  · subst b
    simp [R,one_apply,hk,Ne.symm hi,Ne.symm hk,hj]
  simp [R,one_apply,Ne.symm hj,Ne.symm hb,eq_comm]

end Rotate

/- A fixed positive modulus along this curve gives a nonzero polynomial of degree at most four. -/
section Level

open Polynomial

def levelPoly (a b : ℂ) (c : ℝ) : ℝ[X] :=
  C (Complex.normSq a-c^2) +
  C (2*(a.re*b.re+a.im*b.im)) * X +
  C (Complex.normSq b-c^2+2*(a.im*b.re-a.re*b.im))*X^2 +
  C (Complex.normSq b-c^2)*X^4

lemma not_identical (a b : ℂ) {c : ℝ} (hc : 0 < c) : levelPoly a b c ≠ 0 := by
  intro h
  have he (x : ℝ) := congrArg (Polynomial.eval x) h
  simp only [levelPoly,eval_add,eval_C,eval_mul,eval_X,eval_pow,eval_zero] at he
  have h0 : Complex.normSq a = c^2 := by linarith only [he 0]
  have h1 : a.re*b.re+a.im*b.im = 0 := by linarith only [he 1,he (-1)]
  have h2 : Complex.normSq b = c^2 := by linarith only [he 0,he 1,he (-1),he 2]
  have h3 : a.im*b.re-a.re*b.im = 0 := by linarith only [h0,h1,h2,he 1]
  have hz : Complex.normSq a * Complex.normSq b = 0 := by
    simp only [Complex.normSq_apply]
    linear_combination (a.re*b.re+a.im*b.im) * h1 + (a.im*b.re-a.re*b.im) * h3
  rw [h0,h2] at hz
  exact (show 0 < c^2*c^2 by positivity).ne' hz

lemma eq_poly (a b : ℂ) (c t : ℝ) :
    (levelPoly a b c).eval t = Complex.normSq (a+z t*b) - c^2*(1+Complex.normSq (z t)) := by
  simp [levelPoly,z,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  ring

theorem finite_level (a b : ℂ) {c : ℝ} (hc : 0 < c) :
    {t : ℝ | ‖(r t:ℂ)*(a+z t*b)‖ = c}.Finite := by
  apply (Polynomial.finite_setOfPred_isRoot (not_identical a b hc)).subset
  intro t h
  change ‖(r t:ℂ)*(a+z t*b)‖ = c at h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rpos t)] at h
  change (levelPoly a b c).eval t = 0
  rw [eq_poly,← h,mul_pow,← Complex.normSq_eq_norm_sq]
  linear_combination -Complex.normSq (a+z t*b) * rsq t

lemma preserve (a b : ℂ) (t : ℝ) :
    ‖(r t:ℂ)*(a+z t*b)‖^2 + ‖(r t:ℂ)*(b-star (z t)*a)‖^2 =
      ‖a‖^2 + ‖b‖^2 := by
  have he (w : ℂ) : Complex.normSq (a+w*b) + Complex.normSq (b-star w*a) =
      (1+Complex.normSq w)*(Complex.normSq a+Complex.normSq b) := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  simp only [← Complex.normSq_eq_norm_sq,map_mul,Complex.normSq_ofReal,← mul_add,he,
    ← pow_two,← mul_assoc,rsq,one_mul]

end Level

/- When both rows are in the support, their sum of moduli and sum of squares fix the pair up to order. -/
section Fibers

def hit (S : Finset (Fin d)) (j : Fin d) (c : ℝ) (i k : Fin d) : Set (M d) :=
  {U | ∑ l ∈ S, ‖U l j‖ = c ∧ U i j ≠ 0 ∧ U k j ≠ 0}

lemma pair_choices {a b c d : ℝ} (h : a+b=c+d) (e : a^2+b^2=c^2+d^2) :
    a=c ∨ a=d := by
  rw [← sub_eq_zero (a:=a) (b:=c),← sub_eq_zero (a:=a) (b:=d)]
  have hz : (a-c)*(a-d)=0 := by
    linear_combination e/2 - ((b+c+d-a)/2)*h
  exact mul_eq_zero.mp hz

lemma sum_choices {i k j : Fin d} (hne : i ≠ k) {S : Finset (Fin d)} (hi : i ∈ S)
    (U : M d) {t u : ℝ} {c : ℝ}
    (ht : R i k t * U ∈ hit S j c i k) (hu : R i k u * U ∈ hit S j c i k) :
    ‖(R i k t * U) i j‖ = ‖(R i k u * U) i j‖ ∨
    ‖(R i k t * U) i j‖ = ‖(R i k u * U) k j‖ := by
  have he := ht.1.trans hu.1.symm
  rw [← Finset.add_sum_erase S _ hi,← Finset.add_sum_erase S (fun l => ‖(R i k u * U) l j‖) hi] at he
  have same (l) (h1 : l ≠ i) (h2 : l ≠ k) :
      ‖(R i k t * U) l j‖ = ‖(R i k u * U) l j‖ := by simp [act,h1,h2]
  by_cases hk : k ∈ S.erase i
  · have hs : ∑ l ∈ (S.erase i).erase k, ‖(R i k t * U) l j‖ =
        ∑ l ∈ (S.erase i).erase k, ‖(R i k u * U) l j‖ :=
      Finset.sum_congr rfl fun l hl => same l
        (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
    rw [← Finset.add_sum_erase _ _ hk,
      ← Finset.add_sum_erase _ (fun l => ‖(R i k u * U) l j‖) hk,hs] at he
    apply pair_choices (b:=‖(R i k t * U) k j‖) (by linarith only [he])
    simpa only [act,ite_true,ite_eq_right (Ne.symm hne)] using
      (preserve (U i j) (U k j) t).trans (preserve (U i j) (U k j) u).symm
  · left
    have hs : ∑ l ∈ S.erase i, ‖(R i k t * U) l j‖ =
        ∑ l ∈ S.erase i, ‖(R i k u * U) l j‖ :=
      Finset.sum_congr rfl fun l hl => same l (Finset.mem_erase.mp hl).1
        (fun h => hk (h ▸ hl))
    rw [hs] at he
    exact add_right_cancel he

theorem finite_fiber {i k : Fin d} (hne : i ≠ k) {S : Finset (Fin d)} (hi : i ∈ S)
    (j : Fin d) (c : ℝ) (U : M d) :
    {t : ℝ | R i k t * U ∈ hit S j c i k}.Finite := by
  by_cases h : ∃ t, R i k t * U ∈ hit S j c i k
  · obtain ⟨u,hu⟩ := h
    have h1 := finite_level (U i j) (U k j) (norm_pos_iff.mpr hu.2.1)
    have h2 := finite_level (U i j) (U k j) (norm_pos_iff.mpr hu.2.2)
    apply (h1.union h2).subset
    intro t ht
    have he := sum_choices hne hi U (t:=t) ht hu
    simp only [act i k t,ite_true] at he
    exact he
  · apply Set.finite_empty.subset
    exact fun t ht => (h ⟨t,ht⟩).elim

end Fibers

/- Integrate first over the rotation parameter, then use left invariance in the opposite order. -/
section Averaging

open scoped ENNReal
lemma hit_meas (S : Finset (Fin d)) (j : Fin d) (c : ℝ) (i k : Fin d) :
    MeasurableSet (hit S j c i k) := by
  have h1 : IsClosed {U : M d | ∑ l ∈ S, ‖U l j‖ = c} := by
    apply isClosed_eq _ continuous_const
    fun_prop
  have h2 (a : Fin d) : IsOpen {U : M d | U a j ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  exact h1.measurableSet.inter ((h2 i).measurableSet.inter (h2 k).measurableSet)

lemma R_cont (i k : Fin d) : Continuous (R i k) := by
  apply continuous_matrix
  intro a b
  have hz : Continuous z := by unfold z; fun_prop
  have hr : Continuous r := by
    unfold r
    apply Continuous.inv₀
    · fun_prop
    intro t
    have := Complex.normSq_nonneg (z t)
    positivity
  simp only [R,of_apply]
  split_ifs <;> fun_prop

def invariant (μ : Measure (M d)) := ∀ U ∈ unitaries d,
    Measure.map (fun A : M d => U * A) μ = μ

lemma hit_null (μ : Measure (M d)) [IsProbabilityMeasure μ] (h : invariant μ)
    {i k : Fin d} (hne : i ≠ k) {S : Finset (Fin d)} (hi : i ∈ S)
    (j : Fin d) (c : ℝ) : μ (hit S j c i k) = 0 := by
  let ν : Measure ℝ := volume
  let B := hit S j c i k
  let W := {p : M d × ℝ | R i k p.2 * p.1 ∈ B}
  have hm : MeasurableSet W :=
    (hit_meas S j c i k).preimage (((R_cont i k).comp continuous_snd).mul continuous_fst).measurable
  have hzero : μ.prod ν W = 0 := by
    rw [Measure.prod_apply hm]
    have hq (U : M d) : ν (Prod.mk U ⁻¹' W) = 0 :=
      (finite_fiber hne hi j c U).countable.measure_zero ν
    simp [hq]
  have he (t : ℝ) : μ (Prod.mk t ⁻¹' (Prod.swap ⁻¹' W)) = μ B := by
    change μ ((fun A => R i k t * A) ⁻¹' B) = _
    rw [← Measure.map_apply (by fun_prop) (hit_meas S j c i k), h _ (rot hne t)]
  rw [← Measure.prod_swap,Measure.map_apply measurable_swap hm,
    Measure.prod_apply (measurable_swap hm)] at hzero
  simp only [he,lintegral_const] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by simp [ν])

end Averaging

/- Push normalized Haar measure on the compact unitary group to the ambient matrix space. -/
section Haar

abbrev G (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ
lemma unit_mem {U : M d} : U ∈ Matrix.unitaryGroup (Fin d) ℂ ↔ U ∈ unitaries d := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  exact mul_eq_one_comm

lemma closedU (d : ℕ) : IsClosed (unitaries d) := by
  unfold unitaries
  apply isClosed_eq _ continuous_const
  fun_prop

lemma compactU (d : ℕ) : IsCompact (unitaries d) := by
  let f := fun w : Fin d → V d => Matrix.of w
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply j).comp (continuous_apply i)
  have hcompact := (isCompact_univ_pi (ι:=Fin d) (fun _ => compact_box d)).image hf
  apply hcompact.of_isClosed_subset (closedU d)
  intro U hu
  refine ⟨fun i => U i,?_,rfl⟩
  intro i _ j _
  have he : ∑ k, U i k * star (U i k) = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun A : M d => A i i) (inv hu)
  simp only [Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum] at he
  exact bound (v:=U i) (Complex.ofReal_injective (he.trans Complex.ofReal_one.symm)).le j

theorem normalized (d : ℕ) : ∃ μ : Measure (M d), IsProbabilityMeasure μ ∧
    μ (unitaries d) = 1 ∧ invariant μ := by
  let f : G d → M d := fun u => u.val
  have he' : (↑(Matrix.unitaryGroup (Fin d) ℂ) : Set (M d)) = unitaries d :=
    Set.ext fun _ => unit_mem
  have hc' : IsCompact (↑(Matrix.unitaryGroup (Fin d) ℂ) : Set (M d)) := by
    rw [he']; exact compactU d
  let _ : CompactSpace (G d) := isCompact_iff_compactSpace.mp hc'
  have hc : IsCompact (Set.univ : Set (G d)) := isCompact_univ
  let K : TopologicalSpace.PositiveCompacts (G d) := ⟨⟨Set.univ,hc⟩,by simp⟩
  let ν := Measure.haarMeasure K
  have he : ν Set.univ = 1 := Measure.haarMeasure_self (K₀:=K)
  let _ : IsProbabilityMeasure ν := ⟨he⟩
  have hf : Measurable f := measurable_subtype_coe
  refine ⟨ν.map f,⟨by rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,he]⟩,?_,?_⟩
  · rw [Measure.map_apply hf (closedU d).measurableSet]
    have hpre : f ⁻¹' unitaries d = Set.univ :=
      Set.eq_univ_of_forall fun u => unit_mem.mp u.property
    rwa [hpre]
  · intro U hu
    let g : G d := ⟨U,unit_mem.mpr hu⟩
    have hg := (measurePreserving_mul_left ν g).map_eq
    rw [Measure.map_map (by fun_prop) hf]
    change Measure.map (f ∘ (fun x : G d => g * x)) ν = _
    rw [← Measure.map_map hf (by fun_prop),hg]

end Haar

/- Only finitely many supports, columns and row pairs occur in each dimension. -/
section Answer

lemma null_exception {μ : Measure (M d)} [IsProbabilityMeasure μ] (h : invariant μ) (hd : 2 ≤ d) :
    μ {U : M d | nonzeroOverlaps U ∧ exceptional U} = 0 := by
  let H (S T : Finset (Fin d)) (j i k : Fin d) :=
    if i ∈ S ∧ i ≠ k then hit S j (amp T / amp S) i k else ∅
  have h0 : μ (⋃ S, ⋃ T, ⋃ j, ⋃ i, ⋃ k, H S T j i k) = 0 := by
    apply measure_iUnion_null
    intro S
    apply measure_iUnion_null
    intro T
    apply measure_iUnion_null
    intro j
    apply measure_iUnion_null
    intro i
    apply measure_iUnion_null
    intro k
    unfold H
    split
    · rename_i he
      exact hit_null μ h he.2 he.1 _ _
    · simp
  apply measure_mono_null _ h0
  rintro U ⟨hn,S,T,j,⟨i,hi⟩,he⟩
  let k : Fin d := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hk : i ≠ k := by
    intro he
    have he' := congrArg Fin.val he
    unfold k at he'
    split at he' <;> simp only at he' <;> omega
  simp only [Set.mem_iUnion]
  refine ⟨S,T,j,i,k,?_⟩
  unfold H
  rw [ite_eq_left (show i ∈ S ∧ i ≠ k from ⟨hi,hk⟩)]
  exact ⟨he,hn _ _,hn _ _⟩

lemma all_dimensions (d : ℕ) (hd : 2 ≤ d) : goal d := by
  obtain ⟨μ,hp,hu,hi⟩ := normalized d
  refine ⟨μ,hp.measure_univ,hu,hi,?_⟩
  apply measure_mono_null _ (null_exception hi hd)
  rintro U ⟨hU,hn,_,hf⟩
  exact ⟨hn,Classical.byContradiction fun h => hf (deterministic hd hU hn h)⟩

end Answer

end KD
