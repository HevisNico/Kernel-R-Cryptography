# POET — Round 14: the twins forget, but the clock remembers

## 1. Can two cells recognise "we are both at 0+" without a trace that a third party sees equally well?

**Image.** Two bells at two places ring together only when each hears the other while it is ringing. The ringing leaves nothing in the bronze. But the air carries the time of the ring.

**Native check.** I ran `cell.py` (script: `twins.py`). Setup: the cell's own pulse on port 1, with g = 4. The twin's pulse arrives on port 0 at offset d.

| | alone | d = 0 | d = ±0.05 | d = 0.10 | d = 0.15 |
|---|---|---|---|---|---|
| fire latency | 0.1948 | 0.1785 | 0.179–0.182 | 0.186 | 0.1905 |
| Δz, Δb after quiescence | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 |
| q at rest | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 |

**The owner is right about forgetting.** A recognised coincidence (the merged regime of round 13) writes nothing: no z, no b, and q returns to rest. After the act, the cell's state is bit-identical to a cell that recognised nothing. "Both forget it instantly" holds natively.

**But the recognition is written into the date.** A coincidence advances the fire by up to 0.016, a smooth function of d. The only output of a cell is p_F, so the only way a twin can *know* the other was at 0+ is to receive that pulse. Anyone on the path receives the same pulse, at the same date, with the same precision.

The cells are deterministic and noiseless (unique executions), so the eavesdropper's view equals the twins' view. Maurer's condition, that Eve's view be worse or at least independently noisy, fails. If the twins have private states, the shared bit is a function of (private state, public dates). That is key agreement from a public transcript, which needs a computational assumption beyond our one-way-function-strength material (Impagliazzo–Rudich), and we have no trapdoor.

**Verdict within the native law: killed.** Recognition at 0+ is necessarily a coincidence of public dates.

## 2. The variant "the rest may change": noisy links

Suppose we keep kernel-R's cell law but give the links physical jitter, independent for each receiver: a common broadcast pulse train, received by the twins and by Eve with independent jitter σ.
- Each twin's bit becomes "did the broadcast fall inside my merge window, as opposed to alone?"
- This *is* the satellite model. Advantage distillation and privacy amplification then give a key, even if Eve's jitter is smaller.
- **What kernel-R adds:**
  - the quantiser is a native coincidence detector;
  - the decision is forgotten by law, with no register to erase.
- **What it does not add:** secrecy. All of the secrecy comes from the jitter, exactly as in wireless-reciprocity or Maurer schemes.
- **The forgetting is weaker than it looks:**
  - the bit must be *used*, by a downstream cell or by the distillation protocol, and that use is a stored state;
  - the fire date is still emitted, and in this variant it carries the bit plus jitter to anyone who taps the twin's output.

So the twins must not emit on public paths at all. That reduces the cell to a sampler. The ephemeral key is then an ordinary physical-layer key with a poetic detector. Forward secrecy is already standard: ephemeral Diffie–Hellman, or erasing the key after use.

**Cheapest test (if anyone wants it).** In `cell.py`, add Gaussian jitter to the arrival of a broadcast train at three receivers. Measure the twin–twin bit agreement against twin–Eve agreement as a function of σ, using the merge window as the quantiser. This gives the Maurer rate I(A;B) − I(A;E). I expect it to match a plain threshold quantiser: kernel-R contributes nothing beyond the forgetting.

**Odds of something new here:** about 1%.

## 3. The exact reason (one paragraph)

In kernel-R the act at 0+ leaves no trace *in the cell* (fire writes nothing, and q returns to rest), but it is announced *to the world*: the only output is a pulse whose date is a smooth function of the drive, coincidences included. Recognition between distant cells needs a signal, and a signal in a deterministic, noiseless medium is seen equally well by every listener on its path. The twins therefore share nothing an eavesdropper lacks. With noise added, any secret comes from the noise (Maurer), not from R. The owner's sentence, "the micro-impact gives the secret, but both forget it instantly", describes the *inside* exactly: the forgetting is a native theorem. But the world keeps the clock. A secret born at 0+ would need a 0+ that is not announced, and a kernel-R fire is, by its law, an announcement.

**Keep:** "the act leaves no trace in the cell, only a date in the world". It is a clean native statement, Thm A at the instant of decision, and good framing for the Physical Dichotomy paper.
